# Exact-rational interval calculation for Proposition 3

The original Python calculation supplies a reproducible rational certificate.
The added Lean modules now prove the arithmetic and analytic soundness of a
checker that validates every original enclosure and derives Proposition 3.
Lean 4.19.0 checked the full proof chain, including the 362 derivative
enclosures, four boundary enclosures, partition coverage, and equality
of the projected lists with the original certificate data.
Neither Python output nor JSON data is inserted into `Trusted.lean` or accepted
as an external proof term.

## Results and reproduction

Run using ordinary Python, with optimization flags disabled:

```sh
python3 scripts/certify_counterexample.py
python3 scripts/certify_counterexample.py --verify docs/counterexample_certificate.json
python3 scripts/export_interval_certificate.py
python3 scripts/export_interval_certificate.py --check
python3 scripts/export_analytic_certificate.py
python3 scripts/export_analytic_certificate.py --check
```

Only the Python standard library is needed. The evaluator uses `Fraction` and
integer arithmetic throughout; no floating-point arithmetic or floating-point
transcendental library is used.

The exporter writes `BinaryPair/IntervalCertificate.lean` deterministically from
the JSON and records its SHA-256 digest. Its `--check` option checks that the
generated source matches the JSON; neither exporter command invokes Lean or
validates an analytic enclosure theorem.

The analytic exporter writes `CertificatePrograms.lean`,
`CertificateRows00.lean` through `CertificateRows15.lean`,
`CertificateBoundary.lean` and `CertificateReplay.lean`. It also rehearses the new checked evaluator with exact
rational arithmetic and verifies containment in all 362 original derivative
records and all four original boundary records. This generator rehearsal is
separate from the generated Lean proofs. The two evaluators use different
but compatible analytic bounds. The original Python algorithm is documented
first, followed by the Lean checker.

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

## Lean analytic checker and final proof

`IntervalCertificate.lean` records the original partition, rational signs, and
coverage of every real point in `[1/2,2)`. The generic coverage proof includes
irrational points and shared endpoints, as needed by the mean value theorem.
The new proof chain supplies both its `DerivativeSoundness` and
`BoundarySoundness` predicates for the actual `counterexampleExcess`.

| Module | Proved source-level role |
| --- | --- |
| `CertificateInterval.lean` | Real inclusion for rational interval operations, division domain checks, and outward floor/ceiling rounding to `2^-128` |
| `CertificateExponential.lean` | Exponential enclosures from mathlib's Taylor theorem; acceptance of logarithm hints only after inverse-exponential checks |
| `CertificateSpecial.lean` | Definitions by power series, identities and derivatives of all four relative functions, including zero, and uniform polynomial error bounds |
| `CertificateFormula.lean` | Direct and regular expressions equal the actual `1-Phi`; their derivatives equal the actual parameter derivatives, including index one |
| `CertificateExpr.lean` | Successful interval evaluation encloses the real denotation of an expression; every analytic domain condition is checked |
| `CertificatePrograms.lean` | Exact square-root/parameter enclosures and equality of the three generated expression programs with the actual scalar formulas |
| `CertificateRows00.lean` to `CertificateRows15.lean` | Check 362 derivative rows by kernel reduction |
| `CertificateReplay.lean` | Check that the projected cells cover the original partition in exactly the recorded order |
| `CertificateBoundary.lean` | Check all four function values and their correspondence with the recorded boundary list |
| `CertificateReplayBase.lean` | Checked rows imply the corresponding actual real function/derivative enclosures |
| `DecimalBracket.lean` | Prove boundary soundness and the decimal bracket using only the sign threshold and point evaluations |
| `Proposition3.lean` | Prove derivative soundness, global strict decrease, and Proposition 3 |

The executable checker uses these simplified analytic bounds:

- For a rational endpoint `x` with `|x|≤8`, put `y=x/64`. Use the sum with
  `0≤n<32` and mathlib's error `|y|^32 * 33/(32! * 32)`. Six rounded squarings
  enclose `exp(x)`. Monotonicity then gives interval exponentials.
- A proposed logarithm interval `[L,U]` is accepted only if the proved
  exponential upper bound at `L` is at most the input lower bound, and the input
  upper bound is at most the proved exponential lower bound at `U`. The positive
  input check and inverse-exp order laws establish the logarithm enclosure.
  Python may propose these endpoints, but cannot make an invalid hint pass.
- Each relative-function series has coefficients of absolute value at most
  one. Degree 96 and `|z|≤1/2` give the common tail bound `2^-96` by a geometric
  sum. Interval Horner evaluation encloses the finite polynomial. The series
  identities and termwise derivative theorems are proved separately, so this
  applies to the actual functions through their removable points.

The expression language includes local bindings, which share intermediate
values without weakening their real semantics. Division, exponential-domain,
log-hint and series-radius failures return `none`. Every generated row carries
a proof script that this checker accepts and its output is contained in the
original rational enclosure. The list projection checks ensure that no original
cell or endpoint record has been omitted or replaced.

The final unconditional source declarations are `proposition3`,
`counterexampleExcess_strictAnti`, and `criticalIndex_decimal_bracket`, with
`0.87301452 < criticalIndex < 0.87301453`. Existing root existence and exact-sign
proofs remain independent of this numerical localization. No new axiom was added.

## Reproducing the kernel checks

```sh
lake build BinaryPair.IntervalCertificate
lake build BinaryPair.DecimalBracket
lake build BinaryPair.Proposition3
lake build
lake env lean BinaryPair/AxiomAudit.lean
```

The first command checks partition coverage and signs. The second checks the bracket without compiling the
derivative rows. The third checks the global derivative argument.

The row fields use `by decide +kernel` so that rational division, rounding
and comparisons are reduced by the Lean kernel. The ordinary elaborator
reducer can get stuck on rational arithmetic in Lean 4.19.0.
These computations can be expensive, particularly the 32 cells near the
removable singularity. The generated modules group the rows into four
dependency chains, with synchronous checking within each file. The boundaries
between modules allow Lake to reuse completed batches on subsequent builds.
The original data, analytic test and final list order are unchanged.
