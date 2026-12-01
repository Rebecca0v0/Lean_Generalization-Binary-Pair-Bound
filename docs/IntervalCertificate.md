# Exact-rational interval calculation for Proposition 3

This calculation certifies the numerical claims at the level of a small Python
interval program and the analytic remainder estimates documented below. **It is
not a Lean-kernel proof.** No resulting sign, decimal estimate, or derivative
bound is inserted into `Trusted.lean`, and no Lean theorem may cite the JSON as
though it supplied a proof term.

## Results and reproduction

Run using ordinary Python, with optimization flags disabled:

```sh
python3 scripts/certify_counterexample.py
python3 scripts/certify_counterexample.py --verify docs/counterexample_certificate.json
python3 scripts/export_interval_certificate.py
python3 scripts/export_interval_certificate.py --check
```

Only the Python standard library is needed. The evaluator uses `Fraction` and
integer arithmetic throughout; no floating-point arithmetic or floating-point
transcendental library is used.

The exporter writes `BinaryPair/IntervalCertificate.lean` deterministically from
the JSON and records its SHA-256 digest. Its `--check` option checks that the
generated source matches the JSON; neither exporter command invokes Lean or
validates an analytic enclosure theorem.

The certificate records strict signs at the original requested endpoints
`0.87301` and `0.87302`, and at the tighter rational endpoints:

```text
E(87301452 / 100000000) > 0
E(87301453 / 100000000) < 0.
```

Together with the already established unique crossing, these certify externally
that

```text
0.87301452 < criticalIndex < 0.87301453.
```

In particular the root rounded to five digits after the decimal point is
`0.87301`.

The derivative certificate is an exact partition of `[1/2,2]` into 362 closed
intervals. Each interval has a strictly negative upper bound for `E'`. The
largest recorded upper endpoint is

```text
-105562729572667 / 1000000000000000000 < 0.
```

The intervals meet exactly, with no uncovered gaps. They have widths between
`1/1024` and `1/64`. Verification recomputes every enclosure and checks containment
in the recorded interval, negativity, and exact coverage. The common derivative
bound is conservative; it is not an estimate of the location or value of the
maximum derivative.

## Exact function being evaluated

Write

```text
q = 1/sqrt(2),   r = 1-q,   p = r/2,
Psi_a(x) = 1-Phi_a(x).
```

The exact identity proved in `ExcessOrder.lean` is

```text
E(a) = Psi_a(p) - q Psi_a(r).
```

The square root of 2 is enclosed by two adjacent multiples of `2^-128`.
The enclosure is checked using integer squares, rather than a square-root
approximation supplied by a floating-point routine. The same enclosure is
propagated through `q`, `p`, and `r`.

For `a != 1`, define

```text
u = a-1,
S = x^a + (1-x)^a,
A = log(S),
M = [x^a log(x) + (1-x)^a log(1-x)] / S,
U = exp(log(a) A / [log(2) u]),
K = [u-a log(a)] A / [log(2) u] + a log(a) M / log(2).
```

Direct differentiation gives

```text
Psi_a'(x) = [U(1-K)-1] / u^2,
```

where the prime here means differentiation in the index `a`, with `x` fixed.
The program uses this expression outside `[3/4,5/4]`. All denominators in those
intervals are separated from zero.

## Removing the singularity at a = 1

Merely evaluating the direct formula on an interval containing 1 would be
invalid. Instead define the analytic functions

```text
exprel(z)   = (exp(z)-1)/z = sum(n>=0) z^n/(n+1)!,
log1prel(z) = log(1+z)/z   = sum(n>=0) (-z)^n/(n+1).
```

Their values at zero are both 1. For `u=a-1`, put

```text
T = x log(x) exprel(u log(x))
    + (1-x) log(1-x) exprel(u log(1-x)),
V = log1prel(u) T log1prel(u T) / log(2).
```

Then `S(1+u)=1+uT`, and cancellation gives the regular expression

```text
Psi_(1+u)(x) = -(1+u) V exprel(u V).
```

At `u=0`, this equals binary Shannon entropy, so it matches the definition at
index 1. All series arguments used on the accepted central intervals have
absolute value at most `1/2`; the program checks this condition before use.
A broad candidate interval that fails that check is subdivided, never accepted.

The derivative used in the central intervals is

```text
T' = x log(x)^2 exprel'(u log(x))
     + (1-x) log(1-x)^2 exprel'(u log(1-x)),

V' = [log1prel'(u) T log1prel(uT)
      + log1prel(u) T' log1prel(uT)
      + log1prel(u) T log1prel'(uT) (T+uT')] / log(2),

Psi' = -[V+(1+u)V'] exprel(uV)
       -(1+u)V exprel'(uV) (V+uV').
```

Thus the interval containing index 1 is certified by the analytic continuation
itself; there is no unproved numerical exception or gap around that point.

## Enclosure rules

Every elementary interval operation rounds the lower endpoint downward and the
upper endpoint upward to the grid `2^-128`, using integer quotient operations.
Multiplication considers all four products; reciprocals reject any interval
containing zero. Integer powers account for even powers crossing zero. The
certificate is printed on a coarser `10^-18` grid, again rounded outward.

### Logarithm

For a positive rational input, exact power-of-two range reduction gives
`x=2^k y` with `1 <= y < 2`. Let `z=(y-1)/(y+1)`, so `0 <= z < 1/3`. Then

```text
log(y) = 2 sum(n=0..N-1) z^(2n+1)/(2n+1) + R,
0 <= R <= 2 (1/3)^(2N+1) / [(2N+1)(1-1/9)].
```

Here `N=48`. The same positive-tail series gives an enclosure of `log(2)`.
Interval logarithms use monotonicity and the separately evaluated endpoints.

### Exponential

Range reduction makes `|y| <= 1/8`, with `x=2^k y`. A degree-24 Taylor sum
bounds `exp(y)` with a symmetric remainder of radius

```text
(1/8)^25 / [25! (1-(1/8)/26)].
```

Repeated interval squaring then encloses `exp(x)`. As with logarithms, interval
exponentials use monotonicity at the endpoints.

### Relative functions and their derivatives

The degree is `N=72`, and `rho=1/2` is a checked common radius.

- Both `exprel` and `exprel'` have coefficient magnitudes at most `1/n!`.
  Their omitted tails are bounded in absolute value by
  `rho^(N+1)/[(N+1)! (1-rho/(N+2))]`.
- The `log1prel` tail is at most
  `rho^(N+1)/[(N+2)(1-rho)]` in absolute value.
- The `log1prel'` coefficient magnitudes are at most 1, giving tail bound
  `rho^(N+1)/(1-rho)`.

All these error bounds are exact rational numbers. The series and derivative
series converge uniformly on the checked closed radius, so termwise
operations used above are justified by standard power-series analysis.

## Lean rational certificate and remaining analytic bridge

The mathematical algorithm is a complete interval argument, not a finite grid
sample. However, its execution currently trusts Python's integer/Fraction
implementation and this evaluator, and the transcendental enclosure lemmas are
explained here rather than proved in Lean.

`BinaryPair/IntervalCertificate.lean` now contains all 362 rational derivative
cells and the four boundary-value records. Its proof source uses ordinary
`by decide` for exact partition links, positive cell widths, ordered negative
derivative bounds, and boundary endpoint signs. It does not use `native_decide`
or an external proof oracle. The generic `checkedCover_covers` theorem connects
the finite checker to coverage of every real point in `[1/2,2)`, including
irrational points and shared cell endpoints. This covers the open interval
needed by the mean value theorem.

The two remaining analytic obligations are named explicitly:

- `DerivativeSoundness f`: on every recorded closed cell, the actual real
  derivative of `f` is at most its recorded rational upper bound.
- `BoundarySoundness f`: the actual values of `f` at the four rational indices
  lie in their recorded rational intervals.

The source proves conditional results
`proposition3_of_derivativeSoundness` and
`criticalIndex_bracket_of_boundarySoundness`. The first combines derivative
enclosures, finite coverage, and the mean value theorem; the second combines
boundary enclosures with the established exact sign characterization. Both
retain their soundness premise as an explicit hypothesis. Neither premise is
introduced as an axiom or proved for `counterexampleExcess` by this export.

Discharging those hypotheses still requires Lean proofs of the rational interval
operations, logarithm/exponential remainder bounds, and the regularized function
and derivative identities. Checking rational endpoint signs alone does not show
that they enclose the real function. The JSON is therefore not an unconditional
Lean proof of strict decrease or of the decimal bracket.

In accordance with the user's instruction, no Lean/Lake command was run. The
generated arithmetic and bridge proofs have been statically reviewed; exporter
synchronization and the Python certificate replay were checked separately.

The existing Lean `criticalIndex` and uniqueness/failure-interval theorems remain
independent of this calculation. The script adds externally certified decimal
location and derivative negativity; it does not change their trust boundary.
