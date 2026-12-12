#!/usr/bin/env python3
"""Export checked expression programs and rational witnesses; never run Lean.

The Python evaluation is a generator and an independent rehearsal only.
The generated Lean arithmetic checks and the proved evaluator soundness are
the proof boundary. No Python return value is imported as an axiom.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path

import certify_counterexample as original

ROOT = Path(__file__).resolve().parents[1]
I = original.I
DEGREE = 96


@lru_cache(maxsize=16384)
def exp_point(q: Q) -> I:
    assert abs(q) <= 8
    y = q / 64
    total = sum((y**i / factorial(i) for i in range(32)), Q(0))
    error = abs(y)**32 * Q(33, factorial(32) * 32)
    result = I(total - error, total + error)
    for _ in range(6):
        result = result * result
    return result


def exp_interval(x: I) -> I:
    return I(exp_point(x.lo).lo, exp_point(x.hi).hi)


def log_hint(x: I) -> I:
    assert x.lo > 0
    proposal = original.log(x)
    margin = Q(1, 10**28)
    result = I(proposal.lo - margin, proposal.hi + margin)
    assert exp_point(result.lo).hi <= x.lo
    assert x.hi <= exp_point(result.hi).lo
    return result


def relative(kind: str, x: I) -> I:
    assert x.abs_bound() <= Q(1, 2)
    if kind == "exprel":
        cs = [Q(1, factorial(n + 1)) for n in range(DEGREE + 1)]
    elif kind == "exprelPrime":
        cs = [Q(n + 1, factorial(n + 2)) for n in range(DEGREE + 1)]
    elif kind == "log1prel":
        cs = [Q((-1)**n, n + 1) for n in range(DEGREE + 1)]
    elif kind == "log1prelPrime":
        cs = [Q((-1)**(n + 1) * (n + 1), n + 2) for n in range(DEGREE + 1)]
    else:
        raise ValueError(kind)
    return original.polynomial(x, cs) + I(-Q(1, 2**DEGREE), Q(1, 2**DEGREE))


class Builder:
    def __init__(self, alpha: I):
        q, p, r = original.parameters()
        self.values = [alpha, q, p, r]
        self.ops = []
        self.hints = []
        self.cache = {}

    def node(self, op, *args):
        key = (op, *args)
        if key in self.cache:
            return self.cache[key]
        v = self.values
        if op == "const":
            result = I.point(args[0])
        elif op == "add":
            result = v[args[0]] + v[args[1]]
        elif op == "sub":
            result = v[args[0]] - v[args[1]]
        elif op == "mul":
            result = v[args[0]] * v[args[1]]
        elif op == "div":
            result = v[args[0]] / v[args[1]]
        elif op == "neg":
            result = -v[args[0]]
        elif op == "natpow":
            # Match the verified recursive interval power, not scalar powers.
            result = I.point(1)
            raw_lo, raw_hi = Q(1), Q(1)
            x = v[args[0]]
            for _ in range(args[1]):
                corners = (raw_lo*x.lo, raw_lo*x.hi, raw_hi*x.lo, raw_hi*x.hi)
                raw_lo, raw_hi = min(corners), max(corners)
            result = I(raw_lo, raw_hi)
        elif op == "exp":
            result = exp_interval(v[args[0]])
        elif op == "log":
            result = log_hint(v[args[0]])
            args = (len(self.hints), args[0])
            self.hints.append(result)
        elif op == "relative":
            result = relative(args[0], v[args[1]])
        else:
            raise ValueError(op)
        index = len(v)
        self.values.append(result)
        self.ops.append((index, op, args))
        self.cache[key] = index
        return index

    def c(self, x): return self.node("const", Q(x))
    def add(self, a, b): return self.node("add", a, b)
    def sub(self, a, b): return self.node("sub", a, b)
    def mul(self, a, b): return self.node("mul", a, b)
    def div(self, a, b): return self.node("div", a, b)
    def neg(self, a): return self.node("neg", a)
    def sq(self, a): return self.node("natpow", a, 2)
    def exp(self, a): return self.node("exp", a)
    def log(self, a): return self.node("log", a)
    def rel(self, kind, a): return self.node("relative", kind, a)


def psi(b: Builder, x: int, regular: bool, derivative: bool) -> int:
    a = 0
    one = b.c(1)
    log2 = b.log(b.c(2))
    u = b.sub(a, one)
    y = b.sub(one, x)
    lx, ly = b.log(x), b.log(y)
    if not regular:
        px, py = b.exp(b.mul(a, lx)), b.exp(b.mul(a, ly))
        s = b.add(px, py)
        ls, la = b.log(s), b.log(a)
        exponent = b.div(la, b.mul(log2, u))
        power = b.exp(b.mul(exponent, ls))
        if not derivative:
            return b.mul(b.div(b.neg(a), u), b.sub(power, one))
        mean = b.div(b.add(b.mul(px, lx), b.mul(py, ly)), s)
        k = b.add(b.div(b.mul(b.sub(u, b.mul(a, la)), ls), b.mul(log2, u)),
                  b.div(b.mul(b.mul(a, la), mean), log2))
        return b.div(b.sub(b.mul(power, b.sub(one, k)), one), b.sq(u))
    tx, ty = b.mul(u, lx), b.mul(u, ly)
    t = b.add(b.mul(b.mul(x, lx), b.rel("exprel", tx)),
              b.mul(b.mul(y, ly), b.rel("exprel", ty)))
    lu = b.rel("log1prel", u)
    lut = b.rel("log1prel", b.mul(u, t))
    v = b.div(b.mul(b.mul(lu, t), lut), log2)
    uv = b.mul(u, v)
    er = b.rel("exprel", uv)
    au = b.add(one, u)
    if not derivative:
        return b.neg(b.mul(b.mul(au, v), er))
    tp = b.add(b.mul(b.mul(x, b.sq(lx)), b.rel("exprelPrime", tx)),
               b.mul(b.mul(y, b.sq(ly)), b.rel("exprelPrime", ty)))
    vp = b.div(b.add(b.add(b.mul(b.mul(b.rel("log1prelPrime", u), t), lut),
                          b.mul(b.mul(lu, tp), lut)),
                      b.mul(b.mul(b.mul(lu, t), b.rel("log1prelPrime", b.mul(u, t))),
                            b.add(t, b.mul(u, tp)))), log2)
    return b.sub(b.mul(b.neg(b.add(v, b.mul(au, vp))), er),
                 b.mul(b.mul(b.mul(au, v), b.rel("exprelPrime", uv)),
                       b.add(v, b.mul(u, vp))))


def build(alpha: I, regular: bool, derivative: bool):
    b = Builder(alpha)
    left, right = psi(b, 2, regular, derivative), psi(b, 3, regular, derivative)
    result = b.sub(left, b.mul(1, right))
    return b, result


def rat(q):
    q = Q(q)
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator} / {q.denominator})"


def interval(x):
    return f"⟨{rat(x.lo)}, {rat(x.hi)}⟩"


def program(name, b, result):
    lines = [f"def {name} (hints : List Interval) : Expr :="]
    for index, op, args in b.ops:
        var = lambda i: f"(.var {i})"
        if op == "const":
            expr = f".const {rat(args[0])}"
        elif op in ("add", "sub", "mul", "div"):
            expr = f".{op} {var(args[0])} {var(args[1])}"
        elif op in ("exp", "neg"):
            expr = f".{op} {var(args[0])}"
        elif op == "natpow":
            expr = f".natpow {var(args[0])} {args[1]}"
        elif op == "log":
            expr = f".log (hints.getD {args[0]} (Interval.point 0)) {var(args[1])}"
        elif op == "relative":
            kinds = dict(exprel="expRel", exprelPrime="expRelPrime",
                         log1prel="logRel", log1prelPrime="logRelPrime")
            expr = f".relative .{kinds[args[0]]} {var(args[1])}"
        else:
            raise ValueError(op)
        lines.append(f"  .letE {index} ({expr}) <|")
    lines.append(f"  .var {result}\n")
    return "\n".join(lines)


def render_programs(templates):
    lower = isqrt(2 * original.GRID**2)
    sqrt_interval = I(Q(lower, original.GRID), Q(lower + 1, original.GRID))
    prefix = '''import BinaryPair.CertificateExpr
import BinaryPair.CertificateFormula

/-! Generated arithmetic programs. Hints affect checked interval evaluation,
but never the real denotation of a program. The real denotation is checked below. -/
namespace BinaryPair.Certificate
set_option maxRecDepth 32768

'''
    prefix += f"def sqrtTwoInterval : Interval := {interval(sqrt_interval)}\n\n"
    prefix += '''theorem sqrtTwoInterval_sound : sqrtTwoInterval.Mem (Real.sqrt 2) := by
  have hlo0 : (0 : ℝ) ≤ (sqrtTwoInterval.lo : ℝ) := by norm_num [sqrtTwoInterval]
  have hhi0 : (0 : ℝ) ≤ (sqrtTwoInterval.hi : ℝ) := by norm_num [sqrtTwoInterval]
  have hlo : (sqrtTwoInterval.lo : ℝ) ^ 2 ≤ 2 := by norm_num [sqrtTwoInterval]
  have hhi : (2 : ℝ) ≤ (sqrtTwoInterval.hi : ℝ) ^ 2 := by norm_num [sqrtTwoInterval]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

def parameterQ : Interval := (Interval.rpoint 128 1).rdiv 128 sqrtTwoInterval
def parameterR : Interval := (Interval.rpoint 128 1).rsub 128 parameterQ
def parameterP : Interval := parameterR.rdiv 128 (Interval.rpoint 128 2)

theorem parameterQ_sound : parameterQ.Mem (1 / Real.sqrt 2) := by
  exact Interval.mem_rdiv 128 (by simpa using Interval.mem_rpoint 128 1)
    sqrtTwoInterval_sound (by norm_num [Interval.AvoidsZero, sqrtTwoInterval])

theorem parameterR_sound : parameterR.Mem counterexampleR := by
  simpa only [counterexampleR, Rat.cast_one] using
    Interval.mem_rsub 128 (Interval.mem_rpoint 128 1) parameterQ_sound

theorem parameterP_sound : parameterP.Mem counterexampleP := by
  simpa only [counterexampleP, Rat.cast_ofNat] using
    Interval.mem_rdiv 128 parameterR_sound (Interval.mem_rpoint 128 2)
      (by decide +kernel : (Interval.rpoint 128 2).AvoidsZero)

noncomputable def realEnv (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => 1 / Real.sqrt 2
  | 2 => counterexampleP
  | _ => counterexampleR

def intervalEnv (A : Interval) : ℕ → Interval
  | 0 => A.round 128
  | 1 => parameterQ
  | 2 => parameterP
  | _ => parameterR

theorem intervalEnv_sound {A : Interval} {a : ℝ} (ha : A.Mem a) :
    ∀ n, (intervalEnv A n).Mem (realEnv a n) := by
  intro n
  match n with
  | 0 => exact Interval.mem_round 128 ha
  | 1 => exact parameterQ_sound
  | 2 => exact parameterP_sound
  | n + 3 => exact parameterR_sound

'''
    names = {(False, True): "directDerivativeProgram",
             (True, True): "regularDerivativeProgram",
             (True, False): "valueProgram"}
    for mode, name in names.items():
        b, result = templates[mode]
        prefix += program(name, b, result) + "\n"
    prefix += '''def derivativeProgram (regular : Bool) (hints : List Interval) : Expr :=
  if regular then regularDerivativeProgram hints else directDerivativeProgram hints

theorem directDerivativeProgram_denote (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (directDerivativeProgram hints) = excessDirectPrime a := by
  norm_num [directDerivativeProgram, Expr.denote, realEnv, Function.update_apply,
    excessDirectPrime, psiDirectPrime, directPower, directExponent, powerSum,
    meanLog, powerSumPrime]

theorem regularDerivativeProgram_denote (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (regularDerivativeProgram hints) = excessRegularPrime a := by
  norm_num [regularDerivativeProgram, Expr.denote, realEnv, Function.update_apply,
    excessRegularPrime, psiRegularPrime, regularV, regularVPrime, regularT,
    regularTPrime, exprel, exprelPrime, log1prel, log1prelPrime]

theorem derivativeProgram_denote (regular : Bool) (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (derivativeProgram regular hints) =
      if regular then excessRegularPrime a else excessDirectPrime a := by
  cases regular <;> simp [derivativeProgram,
    directDerivativeProgram_denote, regularDerivativeProgram_denote]

theorem valueProgram_denote (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (valueProgram hints) = excessRegular a := by
  norm_num [valueProgram, Expr.denote, realEnv, Function.update_apply,
    excessRegular, psiRegular, regularV, regularT,
    exprel, log1prel]

end BinaryPair.Certificate
'''
    return prefix


def proof_header(dependency):
    return f"""import BinaryPair.{dependency}

/-! Generated rational data. Lean checks each row by kernel reduction.
Keep evaluation synchronous within a file to bound memory consumption. -/
namespace BinaryPair.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

"""


def render_replay(data, rows, boundary):
    # Give the 32 more expensive removable-formula cells their own batches.
    # Four independent chains limit the number of concurrent kernel checks.
    batches = [0, 32, 64, 96, 128, 136, 144, 152, 160,
               186, 212, 238, 264, 289, 314, 339, 362]
    assert len(rows) == batches[-1]
    assert all(reg == (128 <= i < 160) for i, (reg, _, _) in enumerate(rows))
    # Stagger the memory-intensive batches 4–7 across the four chains.
    chains = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 10, 14, 6), (3, 11, 15, 7)]
    assert sorted(i for chain in chains for i in chain) == list(range(len(batches) - 1))
    previous = {j: i for chain in chains for i, j in zip(chain, chain[1:])}
    modules = {}
    batch = 0
    footer = "end BinaryPair.Certificate\n"

    def name(i):
        return f"CertificateRows{i:02d}"

    for idx, (raw, (reg, hints, _)) in enumerate(zip(data["derivative_partition"], rows)):
        if idx == batches[batch]:
            dependency = name(previous[batch]) if batch in previous else "CertificateReplayBase"
            text = proof_header(dependency)
        lo, hi = map(Q, raw["alpha"])
        dl, du = map(Q, raw["derivative"])
        text += f"def derivativeProof{idx:03d} : DerivativeProof where\n"
        text += f"  cell := ⟨{rat(lo)}, {rat(hi)}, {rat(dl)}, {rat(du)}⟩\n"
        text += f"  regular := {str(reg).lower()}\n  hints := [\n"
        text += ",\n".join("    " + interval(h) for h in hints) + "]\n"
        text += "  checked := by decide +kernel\n\n"
        if idx + 1 == batches[batch + 1]:
            modules[name(batch)] = text + footer
            batch += 1
    text = "".join(f"import BinaryPair.{name(chain[-1])}\n" for chain in chains)
    text += proof_header("CertificateBoundary")
    text += "def derivativeProofs : List DerivativeProof := [\n  "
    text += ",\n  ".join(f"derivativeProof{i:03d}" for i in range(len(rows))) + "]\n\n"
    text += '''theorem derivativeProofs_cells_eq :
    derivativeProofs.map DerivativeProof.cell = IntervalCertificate.derivativePartition := by
  decide +kernel

'''
    modules["CertificateReplay"] = text + footer
    text = proof_header("CertificateReplayBase")
    for idx, (raw, (_, hints, _)) in enumerate(zip(data["root_bracket_signs"], boundary)):
        a = Q(raw["alpha"])
        lo, hi = map(Q, raw["excess"])
        text += f"def boundaryProof{idx} : BoundaryProof where\n"
        text += f"  cell := ⟨{rat(a)}, {rat(lo)}, {rat(hi)}⟩\n  hints := [\n"
        text += ",\n".join("    " + interval(h) for h in hints) + "]\n"
        text += "  checked := by decide +kernel\n\n"
    text += "def boundaryProofs : List BoundaryProof := [\n  "
    text += ", ".join(f"boundaryProof{i}" for i in range(len(boundary))) + "]\n\n"
    text += '''theorem boundaryProofs_cells_eq :
    boundaryProofs.map BoundaryProof.cell = IntervalCertificate.boundaryCells := by
  decide +kernel

'''
    modules["CertificateBoundary"] = text + footer
    return modules


def main():
    if not __debug__:
        raise RuntimeError("Do not run the certificate exporter with Python optimization flags")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check deterministic exports")
    parser.add_argument("--probe", action="store_true", help="only rehearse all arithmetic")
    args = parser.parse_args()
    data = json.loads((ROOT / "docs/counterexample_certificate.json").read_text())
    rows = []
    templates = {}
    failures = []
    for idx, row in enumerate(data["derivative_partition"]):
        lo, hi = map(Q, row["alpha"])
        reg = lo >= Q(3, 4) and hi <= Q(5, 4)
        b, result = build(I(lo, hi), reg, True)
        actual = b.values[result]
        bound_lo, bound_hi = map(Q, row["derivative"])
        assert actual.hi < 0
        if not (bound_lo <= actual.lo <= actual.hi <= bound_hi):
            failures.append(idx)
        rows.append((reg, b.hints, actual))
        if (reg, True) in templates:
            assert b.ops == templates[reg, True][0].ops
        templates.setdefault((reg, True), (b, result))
    boundary = []
    for row in data["root_bracket_signs"]:
        a = Q(row["alpha"])
        b, result = build(I.point(a), True, False)
        actual = b.values[result]
        lo, hi = map(Q, row["excess"])
        assert lo <= actual.lo <= actual.hi <= hi
        boundary.append((True, b.hints, actual))
        templates.setdefault((True, False), (b, result))
    print(f"Replayed {len(rows)} derivative cells and {len(boundary)} boundary cells.")
    print(f"Cells not contained in the original recorded enclosure: {failures}")
    assert not failures, "Cannot export a soundness proof for a narrower enclosure"
    if args.probe:
        return
    outputs = {
        ROOT / "BinaryPair/CertificatePrograms.lean": render_programs(templates),
        **{ROOT / f"BinaryPair/{name}.lean": contents
           for name, contents in render_replay(data, rows, boundary).items()},
    }
    for path, contents in outputs.items():
        if args.check:
            assert path.read_text() == contents, f"Out-of-date generated file: {path}"
        elif not path.exists() or path.read_text() != contents:
            path.write_text(contents)
    print("Checked deterministic exports." if args.check else "Exported Lean programs and proof-carrying data.")
    print("The exporter only checks the Python calculations and generated source. Run Lake to check the Lean proofs.")


if __name__ == "__main__":
    main()
