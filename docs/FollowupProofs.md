# Follow-up proofs

These are mathematical explanations of newly written Lean proof scripts.
No Lean/Lake process was run: source review is not kernel validation.

## The critical index without a numerical axiom

Let `q = 1/sqrt(2)`, `r = 1-q`, `p = r/2`, and `Ψa = 1-Φa`.
For the exact Z-channel already formalized, direct substitution gives

```text
E(a) = Ψa(p) - q Ψa(r).
```

`ExcessOrder.lean` proves `Ψa(r)>0` and defines

```text
N(a) = E(a)/Ψa(r) = Ψa(p)/Ψa(r) - q.
```

The chord of the concave transfer map joining `(x,F(x))` to `(1,1)` gives

```text
(1-F(y))/(1-F(x)) ≤ (1-y)/(1-x)   for 0≤x≤y≤1 and x<1.
```

Take `x=Φa(r)`, `y=Φa(p)`. Thus `N` is nonincreasing in the index.
The positive normalizing factor preserves signs and zeros. This statement
alone does not show that the unnormalized excess `E` is strictly decreasing.

`Continuity.lean` proves continuity directly from real powers, logarithms and
division at every positive index other than one. At one it uses exactly the
Shannon-limit assertion already stated in the authorized Chen–Nair reference,
Remark 6. The positive sign at one half is the exact radical counterexample.
The negative sign at one follows from Guo's equality characterization: this
pair is neither independent nor DSBS. The intermediate value theorem yields
a zero strictly between one half and one.

`AnalyticExcess.lean` proves the explicit formula is real analytic on `(0,1)`.
If two distinct zeros existed, the monotonicity of `N` would force an interval
of zeros for `E`. The identity theorem for real analytic functions would then
force `E` to vanish on `(0,1)`, contradicting its positive value at one half.
For indices in `[1,2]`, Theorem 1 and its equality characterization give strict
negative excess, so no further zero is possible there either.

`Threshold.lean` defines `criticalIndex` by this existence theorem and proves

```text
1/2 < criticalIndex < 1,
E(a) > 0  iff  a < criticalIndex,
E(a) = 0  iff  a = criticalIndex,
criticalIndex < a  implies  E(a) < 0
```

for `a∈[1/2,2]`. Consequently the proposed universal bound fails for every
`a∈[1/2,criticalIndex)`. No decimal approximation is used in these proofs.

`proposition3_iff_strictAnti` separates the strict-decrease clause from the
other qualitative conclusions. None of the crossing theorems assumes it.

`StrictExcess.lean` strengthens the order result. The normalized excess is
analytic on `(0,1)` and has no constant interval: otherwise the analytic identity
theorem would equate its positive half-index value with its zero at `criticalIndex`.
Consequently `N` is strictly decreasing on `[1/2,1)`. On the nonnegative branch,
the positive nonincreasing factor `Psi_a(r)` preserves strict decrease of
`E=Psi_a(r)N`. This proves strict decrease of the original excess on
`[1/2,criticalIndex]`. Its exact sign theorem supplies comparisons across the
root, so `proposition3_iff_strictAnti_after_critical` reduces the strict-order
claim to `[criticalIndex,2]`.

A sufficient analytic inequality for the full strict-order claim is
`∂a Φa(p) > q ∂a Φa(r)` for the fixed `p,r,q` above (with the removable
index one handled separately). The composition-convexity result alone does not
supply this absolute parameter-derivative comparison. After the zero, the
product `E(a)=Ψa(r)N(a)` has a decreasing positive factor and a negative factor;
monotonicity of both factors does not determine the product's derivative sign.

The exact-rational interval calculation covers this derivative inequality on all
of `[1/2,2]`, including the regularized index one. The `Certificate*` modules now
prove the real soundness of its rounded arithmetic, exponential and relative
series bounds, checked logarithm hints, and actual derivative formulas. Concrete
proof-carrying rows validate the original 362 derivative records and four boundary
records using ordinary `by decide` scripts. `Proposition3.lean` supplies both
formerly explicit soundness arguments and concludes full strict decrease and
`0.87301452 < criticalIndex < 0.87301453`. See
[IntervalCertificate.md](IntervalCertificate.md) for the full proof chain.
These source proofs, including `decide`, remain unexecuted as requested.

## Curvature and the sub-Shannon singularity

`Curvature.lean` differentiates the actual real-power expression twice. Writing
`v=log(a)/(log(2)(a-1))`, `S=p^a+(1-p)^a`, the formula is

```text
Phi_a''(p) = a v/(a-1) S^(v-2) [(v-1)(S')² + S S''],
kappa(a) = Phi_a''(1/2) = 4 a v.
```

The center normalization is already an authorized Chen--Nair premise; the
derivative calculation is proved here. The module proves positive center
curvature for every `a>0`, the Shannon identity `rho_1=1`, and
`rho_2(p)=4p(1-p)` with its unique maximum at `p=1/2`.

`CurvatureTaylor.lean` proves interior smoothness from the actual real-power
formula and applies second-order Taylor--Peano. At the center the constant and
linear terms vanish, so `Phi_a(p)/(p-1/2)^2` tends to `kappa(a)/2`. Dividing by
the positive Shannon limit gives `Phi_a(p)/Phi_1(p) → kappa(a)/kappa(1)` at the
punctured center. No differentiability of the inverse at zero is assumed.

For `0<a<1`, `CurvatureBoundary.lean` rewrites
`rho_a(p) p^(1-a)` into an expression continuous at zero. Every remaining power
of `p` has a positive exponent, giving the exact right-sided limit `a`. Since
`p^(1-a)` tends to zero, the positive limit implies that `rho_a` is unbounded
above on `(0,1)`. This supplies the whole sub-Shannon part of the classification,
without misusing a real-valued supremum on an unbounded set.

For `1≤a≤2`, `CurvatureUpper.lean` uses the concave transport
`F=Phi_a o Phi_1^{-1}` and the center ratio limit to bound every secant slope
of `F` by `K=kappa(a)/kappa(1)`. Thus `H(x)=Kx-F(x)` is both convex and
nondecreasing. The Shannon function is convex by its explicitly positive
second derivative, so `H(Phi_1(p))=K Phi_1(p)-Phi_a(p)` is convex. Monotonicity
of its first derivative then gives `Phi_a''≤K Phi_1''`, hence `rho_a≤1`.
The same argument is recorded locally for later strict comparisons.

`CurvatureClassification.lean` combines both branches: for `0<a≤2`, the
curvature range is bounded above exactly when `a≥1`, and exactly in that case
it has greatest element one. The balanced input attains that value. This
establishes the maximum-value classification separately from uniqueness.

`CurvatureStrict.lean` supplies uniqueness for `1<a≤2`. Here `K>1`. Equality
`F(z)=Kz` at any `z>0` would force `F(t)=Kt` for `0≤t≤z` by concavity and
the already proved tangent bound. This gives `Phi_a=K Phi_1` near the center.
Spatial real analyticity extends that identity throughout `(0,1)`; continuity
at zero and the common value one force `K=1`, a contradiction. Thus
`F(z)/z<K` for each positive `z`. At a noncentral probability, choose
`0<z<Phi_1(p)` and a small neighborhood with its Shannon image above `z`.
The local second-derivative comparison uses the strictly smaller constant
`F(z)/z`, proving `rho_a(p)<1`. The combined equality statement is

```text
for 1≤a≤2 and 0<p<1:
rho_a(p)=1  iff  a=1 or p=1/2.
```

Neither the strict tangent inequality nor its analyticity argument is imported
from the references.

## Local terms and the omitted cubic contribution

For `A=s(1-s)` the posterior increments are `Ak/q` and `-Ak/(1-q)`.
`LocalAnalysis.lean` derives their second, third and fourth moments exactly,
including null-output cases through the existing total-division convention.
In particular the third moment is

```text
(Ak)^3 (1-2q) / (q²(1-q)²).
```

An exact Taylor decomposition separates the quadratic term, the cubic term,
and the expectation of a defined residual. Error-bound theorems retain their
explicit pointwise residual hypotheses. They do not turn a Taylor expansion
into an unannounced assumption.

`WeakChannel.lean` now instantiates a genuine second-order Taylor theorem for
arbitrary fixed `s,c0∈(0,1)` and the concrete path
`c=c0(1-k)`, `d=(1-c0)(1-k)`. It proves admissibility, the exact output mass
`q(k)=c0+(s-c0)k`, and the actual posterior expressions. The mean-zero linear
terms cancel, and the posterior paths compose with the actual family's Peano
residual. Thus, along valid channels as `k→0+`,

```text
H_Phi_a = Phi_a''(s) s²(1-s)² k²/[2 q(k)(1-q(k))] + o(k²),
H_Phi_a/k² → Phi_a''(s) s²(1-s)²/[2 c0(1-c0)].
```

This proof has no residual-bound premise and applies to every fixed positive
index, including one. It supplies the correct general second-order assertion
without claiming that the next term vanishes.

For the actual Shannon member, the first three derivatives are computed from
the explicit logarithmic formula. This proves the curvature ratio is identically
one on the interior and certifies the nonzero cubic coefficient
`-27/(256 log 2)` at `s=1/4`, `c₀=1/3`. The file also contains a Taylor–Peano
small-o theorem. A separate cubic-polynomial posterior-entropy example has an
exact `O(k³)` residual that is not `O(k⁴)`, including the right-sided valid-channel
limit. This polynomial example is not misidentified as a Rényi-family theorem.

`ShannonAsymptotic.lean` completes the argument for the actual `Φ₁` function.
It composes the pointwise Taylor–Peano residual with the two posterior paths,
proves the weighted residual is `o(k³)`, and identifies the resulting expression
with the actual binary-pair entropy minus the quadratic term. Consequently:

```text
lim(k→0, k≠0) [actual Shannon entropy - quadratic term]/k³
  = -27/(256 log 2) ≠ 0.
```

`weakShannonRemainder_eq_rational` identifies the exact printed quadratic expression.
The `weakShannonActualRemainder_*` theorems state the right-sided limit and
quartic-bound refutation directly for the literal binary-pair entropy.
The module also proves an `O(k³)` estimate and disproves `O(k⁴)` along `k→0+`, where
the concrete path consists of valid channels. This closes the gap between the
pointwise Taylor theorem and the manuscript's channel-level expansion.

## The distinguished input

Set `A=sqrt(c(1-c))` and `B=sqrt(d(1-d))`. `ChannelCoefficient.lean` proves

```text
eta q(1-q) - k² s(1-s) = eta [A(1-s)-Bs]².
```

It follows that the local coefficient is bounded by eta. On a nonconstant
interior channel, equality holds exactly at `s=A/(A+B)`. That input attains
the maximum over all input probabilities. These are algebraic proofs without
new analytic assumptions.

The distribution-dependent KL comparison is kept distinct from this local
calculation. Its imported result is precisely Guo §4.2, with `0<s<1`, `c>0`,
`d>0`, `c+d<1`. The unrestricted equality claim in the new manuscript is not
assumed. `constantChannelExample_equality_nonunique` supplies a concrete
counterexample to deleting those hypotheses.
