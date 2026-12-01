#!/usr/bin/env python3
"""Exact-rational interval certificate for the fixed Z-channel.

No binary floating-point arithmetic, external packages, Lean, or Lake is used.
This is a computational certificate with documented analytic bounds, NOT a
Lean-kernel proof. Run without arguments to generate the JSON certificate;
run --verify PATH to recompute and check every recorded interval.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path

BITS = 128
GRID = 1 << BITS
LOG_TERMS = 48
EXP_DEGREE = 24
REL_DEGREE = 72
OUTPUT_GRID = 10**18
ROOT_CHECKS = (Q(87301, 100000), Q(43651, 50000),
               Q(87301452, 100000000), Q(87301453, 100000000))


def floor_grid(x: Q, grid: int = GRID) -> Q:
    return Q((x.numerator * grid) // x.denominator, grid)


def ceil_grid(x: Q, grid: int = GRID) -> Q:
    return -floor_grid(-x, grid)


@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("Reversed interval")
        object.__setattr__(self, "lo", floor_grid(Q(self.lo)))
        object.__setattr__(self, "hi", ceil_grid(Q(self.hi)))

    @staticmethod
    def point(x) -> I:
        return I(Q(x), Q(x))

    def __add__(self, other):
        other = as_interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return as_interval(other) - self

    def __mul__(self, other):
        other = as_interval(other)
        corners = (self.lo * other.lo, self.lo * other.hi,
                   self.hi * other.lo, self.hi * other.hi)
        return I(min(corners), max(corners))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ValueError("Division by an interval containing zero")
        return I(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * as_interval(other).reciprocal()

    def __rtruediv__(self, other):
        return as_interval(other) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError("Only nonnegative integer powers are supported")
        if n == 0:
            return I.point(1)
        if n % 2:
            return I(self.lo**n, self.hi**n)
        lower = 0 if self.lo <= 0 <= self.hi else min(self.lo**n, self.hi**n)
        return I(lower, max(self.lo**n, self.hi**n))

    def abs_bound(self):
        return max(abs(self.lo), abs(self.hi))

    def serial(self):
        return [str(floor_grid(self.lo, OUTPUT_GRID)),
                str(ceil_grid(self.hi, OUTPUT_GRID))]


def as_interval(x):
    return x if isinstance(x, I) else I.point(x)


def symmetric_error(radius: Q) -> I:
    return I(-radius, radius)


@lru_cache(maxsize=4096)
def log_point(x: Q) -> I:
    """atanh series after exact power-of-two range reduction."""
    if x <= 0:
        raise ValueError("log requires a positive argument")
    y, k = x, 0
    while y < 1:
        y *= 2
        k -= 1
    while y >= 2:
        y /= 2
        k += 1
    z = I.point((y - 1) / (y + 1))
    z2, term, total = z * z, z, I.point(0)
    for n in range(LOG_TERMS):
        total += term / (2 * n + 1)
        term *= z2
    # 0 <= z < 1/3. The omitted positive terms are bounded geometrically.
    remainder = 2 * Q(1, 3)**(2 * LOG_TERMS + 1) / (
        (2 * LOG_TERMS + 1) * (1 - Q(1, 9)))
    answer = 2 * total + I(0, remainder)
    if k:
        answer += k * log_two()
    return answer


@lru_cache(maxsize=1)
def log_two() -> I:
    # Dedicated evaluator avoids recursion in range reduction.
    z, term, total = I.point(Q(1, 3)), I.point(Q(1, 3)), I.point(0)
    for n in range(LOG_TERMS):
        total += term / (2 * n + 1)
        term *= z * z
    remainder = 2 * Q(1, 3)**(2 * LOG_TERMS + 1) / (
        (2 * LOG_TERMS + 1) * (1 - Q(1, 9)))
    return 2 * total + I(0, remainder)


def log(x: I) -> I:
    if x.lo <= 0:
        raise ValueError("log interval is not positive")
    return I(log_point(x.lo).lo, log_point(x.hi).hi)


def exp_point(x: Q) -> I:
    """Taylor series at |x/2^k| <= 1/8, followed by k squarings."""
    y, k = x, 0
    while abs(y) > Q(1, 8):
        y /= 2
        k += 1
    iy, term, total = I.point(y), I.point(1), I.point(1)
    for n in range(1, EXP_DEGREE + 1):
        term = term * iy / n
        total += term
    r = Q(1, 8)
    remainder = r**(EXP_DEGREE + 1) / factorial(EXP_DEGREE + 1) / (
        1 - r / (EXP_DEGREE + 2))
    total += symmetric_error(remainder)
    for _ in range(k):
        total = total**2
    return total


def exp(x: I) -> I:
    return I(exp_point(x.lo).lo, exp_point(x.hi).hi)


def polynomial(x: I, coefficients) -> I:
    result = I.point(0)
    for coefficient in reversed(coefficients):
        result = result * x + coefficient
    return result


def exprel(x: I, derivative: bool = False) -> I:
    """Entire (exp(x)-1)/x or its first derivative, including x=0."""
    if x.abs_bound() > Q(1, 2):
        raise ValueError("exprel series argument exceeds the certified radius")
    if derivative:
        coefficients = [Q(n + 1, factorial(n + 2)) for n in range(REL_DEGREE + 1)]
    else:
        coefficients = [Q(1, factorial(n + 1)) for n in range(REL_DEGREE + 1)]
    # Both series' coefficients have absolute value <= 1/n!.
    r = Q(1, 2)
    remainder = r**(REL_DEGREE + 1) / factorial(REL_DEGREE + 1) / (
        1 - r / (REL_DEGREE + 2))
    return polynomial(x, coefficients) + symmetric_error(remainder)


def log1prel(x: I, derivative: bool = False) -> I:
    """Analytic log(1+x)/x or its derivative on |x| <= 1/2."""
    if x.abs_bound() > Q(1, 2):
        raise ValueError("log1prel series argument exceeds the certified radius")
    if derivative:
        coefficients = [Q((-1)**(n + 1) * (n + 1), n + 2)
                        for n in range(REL_DEGREE + 1)]
        remainder = Q(1, 2)**(REL_DEGREE + 1) / (1 - Q(1, 2))
    else:
        coefficients = [Q((-1)**n, n + 1) for n in range(REL_DEGREE + 1)]
        remainder = Q(1, 2)**(REL_DEGREE + 1) / (
            (REL_DEGREE + 2) * (1 - Q(1, 2)))
    return polynomial(x, coefficients) + symmetric_error(remainder)


@lru_cache(maxsize=1)
def parameters():
    lower = isqrt(2 * GRID * GRID)
    assert lower * lower <= 2 * GRID * GRID < (lower + 1)**2
    sqrt_two = I(Q(lower, GRID), Q(lower + 1, GRID))
    q = 1 / sqrt_two
    r = 1 - q
    p = r / 2
    return q, p, r


@lru_cache(maxsize=4)
def log_parameter(x: I):
    return log(x), log(1 - x)


def psi_direct(a: I, x: I, derivative: bool = False) -> I:
    """The displayed explicit formula, used away from alpha=1."""
    lx, ly = log_parameter(x)
    power_x, power_y = exp(a * lx), exp(a * ly)
    s = power_x + power_y
    log_s, log_a = log(s), log(a)
    u = a - 1
    v = log_a / (log_two() * u)
    power = exp(v * log_s)
    if not derivative:
        return -a / u * (power - 1)
    mean_log = (power_x * lx + power_y * ly) / s
    k = (u - a * log_a) * log_s / (log_two() * u) + a * log_a * mean_log / log_two()
    return (power * (1 - k) - 1) / u**2


def psi_regular(a: I, x: I, derivative: bool = False) -> I:
    """Cancellation-free analytic continuation through alpha=1.

    T = (S(1+u)-1)/u, V = log1prel(u) T log1prel(u T)/log(2),
    Psi = -(1+u) V exprel(u V). All removable points use power series.
    """
    u = a - 1
    lx, ly = log_parameter(x)
    tx, ty = u * lx, u * ly
    t = x * lx * exprel(tx) + (1 - x) * ly * exprel(ty)
    logrel_u, logrel_ut = log1prel(u), log1prel(u * t)
    v = logrel_u * t * logrel_ut / log_two()
    er = exprel(u * v)
    if not derivative:
        return -(1 + u) * v * er
    tprime = x * lx**2 * exprel(tx, True) + (1 - x) * ly**2 * exprel(ty, True)
    vprime = (log1prel(u, True) * t * logrel_ut +
              logrel_u * tprime * logrel_ut +
              logrel_u * t * log1prel(u * t, True) * (t + u * tprime)) / log_two()
    return -(v + (1 + u) * vprime) * er - (
        (1 + u) * v * exprel(u * v, True) * (v + u * vprime))


def excess(a: I, derivative: bool = False) -> I:
    q, p, r = parameters()
    use_regular = a.lo >= Q(3, 4) and a.hi <= Q(5, 4)
    evaluator = psi_regular if use_regular else psi_direct
    return evaluator(a, p, derivative) - q * evaluator(a, r, derivative)


def certify_derivative():
    leaves = []
    stack = [(Q(1, 2), Q(3, 4), 0), (Q(3, 4), Q(5, 4), 0),
             (Q(5, 4), Q(2), 0)]
    while stack:
        lo, hi, depth = stack.pop()
        try:
            bound = excess(I(lo, hi), derivative=True)
        except ValueError:
            bound = None
        if bound is not None and bound.hi < 0:
            leaves.append({"alpha": [str(lo), str(hi)], "derivative": bound.serial()})
            continue
        if depth >= 20:
            raise ArithmeticError(f"Failed to certify derivative on [{lo},{hi}]")
        mid = (lo + hi) / 2
        stack.append((mid, hi, depth + 1))
        stack.append((lo, mid, depth + 1))
    return sorted(leaves, key=lambda item: Q(item["alpha"][0]))


def check_cover(leaves):
    cursor = Q(1, 2)
    for leaf in leaves:
        lo, hi = map(Q, leaf["alpha"])
        assert lo == cursor and lo < hi, "Derivative intervals do not form an exact partition"
        lower, upper = map(Q, leaf["derivative"])
        assert lower <= upper < 0, "Nonnegative derivative bound"
        cursor = hi
    assert cursor == 2, "Derivative partition does not cover the entire index interval"


def generate():
    signs = []
    for a in ROOT_CHECKS:
        value = excess(I.point(a))
        signs.append({"alpha": str(a), "excess": value.serial()})
    assert Q(signs[0]["excess"][0]) > 0
    assert Q(signs[1]["excess"][1]) < 0
    assert Q(signs[2]["excess"][0]) > 0
    assert Q(signs[3]["excess"][1]) < 0
    leaves = certify_derivative()
    check_cover(leaves)
    return {
        "method": "Exact rational outward-rounded intervals with explicit Taylor remainder bounds",
        "status": "Python certificate, not a Lean-kernel proof",
        "precision_bits": BITS,
        "log_terms": LOG_TERMS,
        "exp_degree": EXP_DEGREE,
        "relative_function_degree": REL_DEGREE,
        "root_bracket_signs": signs,
        "derivative_partition": leaves,
    }


def verify(data):
    assert data["precision_bits"] == BITS
    assert data["log_terms"] == LOG_TERMS
    assert data["exp_degree"] == EXP_DEGREE
    assert data["relative_function_degree"] == REL_DEGREE
    signs = data["root_bracket_signs"]
    assert len(signs) == len(ROOT_CHECKS)
    assert tuple(Q(item["alpha"]) for item in signs) == ROOT_CHECKS
    for sign in signs:
        actual = excess(I.point(Q(sign["alpha"])))
        lo, hi = map(Q, sign["excess"])
        assert lo <= actual.lo <= actual.hi <= hi
    assert Q(signs[0]["excess"][0]) > 0
    assert Q(signs[1]["excess"][1]) < 0
    assert Q(signs[2]["excess"][0]) > 0
    assert Q(signs[3]["excess"][1]) < 0
    check_cover(data["derivative_partition"])
    for leaf in data["derivative_partition"]:
        actual = excess(I(*map(Q, leaf["alpha"])), derivative=True)
        lo, hi = map(Q, leaf["derivative"])
        assert lo <= actual.lo <= actual.hi <= hi


def main():
    if not __debug__:
        raise RuntimeError("Do not run the certificate checker with Python optimization flags")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path, help="Recompute every bound in an existing certificate")
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "docs/counterexample_certificate.json")
    args = parser.parse_args()
    if args.verify:
        data = json.loads(args.verify.read_text())
        verify(data)
        action = "Verified"
    else:
        data = generate()
        args.output.write_text(json.dumps(data, indent=2) + "\n")
        action = "Generated"
    upper = max(Q(item["derivative"][1]) for item in data["derivative_partition"])
    print(f"{action} exact-rational certificate with {len(data['derivative_partition'])} derivative intervals.")
    print("Certified signs: E(0.87301) > 0 and E(0.87302) < 0.")
    print("Finer certified bracket: 0.87301452 < critical index < 0.87301453.")
    print(f"Uniform derivative upper bound from partition: {upper} < 0.")
    print("This is not a Lean-kernel proof; no Lean/Lake command was executed.")


if __name__ == "__main__":
    main()
