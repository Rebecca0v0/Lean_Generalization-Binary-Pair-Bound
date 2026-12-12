# Trust boundary

The sole information-theoretic/analytic external assumptions are the six
`axiom` declarations in `BinaryPair/Trusted.lean`. These are imported mathematical
results, not a claim that corresponding Lean proofs have been checked.

| Namespace and declarations | Authorized source |
| --- | --- |
| `ChenNair.lower_transfer` | [5, Lemma 2], after complementing Ψ to Φ; normalization/order from Lemma 1 |
| `ChenNair.upper_transfer` | [5, Lemma 4], with the same coordinate change |
| `Guo.sharp`, `sharp_eq_iff` | [4, Theorem 2.1], divided by `log 2` to express information in bits |
| `Guo.z_channel` | [4, Lemma D.1], with strict input/channel hypotheses |
| `Guo.interior_channel` | [4, §4.2], `0<s<1`, `c>0`, `d>0`, `c+d<1` retained |

Fourteen earlier assumptions now have proofs. The formulas for symmetry,
normalization and the two elementary endpoints are in `Quadratic.lean`.
`SpatialOrder.lean` proves strict decrease from strict convexity of the
symmetrized summands (using their negatives for subunit powers).
`Inverse.lean` obtains the range and the inverse laws by reflection,
the intermediate value theorem and uniqueness.
`ShannonLimit.lean` treats the removable limit via continuous divided differences.

`KLRange.lean` proves data processing and the range of the explicit supremum.
Independence gives zero directly. The DSBS formula is a consequence of the
Shannon equality case and strict decrease on the left branch, so it still
depends on `Guo.sharp_eq_iff`.

The proof of Conjecture 1 uses no paper inputs. Its import graph excludes
`Trusted.lean`. The index-two inverse is evaluated from the level set
directly. The positive result for indices at least one in
`admissible_two_iff` uses the Shannon bound and the transfer result.

The lower and upper transfer axioms package complementary concavity together
with the source paper's endpoint and order properties. They are only for the
same-side index ranges; extending across index one is a new derived theorem.

No unrestricted `s* = eta iff s = s0` statement is imported. Guo's interior
hypotheses must not be dropped at deterministic or independent channels.

The general curvature classification is derived from the existing transfer
premise, explicit spatial derivatives, Taylor--Peano limits, and real analytic
continuation. It includes unboundedness below one, maximum one above one, and
strict uniqueness except at the Shannon member. The arbitrary-interior weak
channel expansion is also proved from the actual family's Taylor residual;
there is no new remainder-bound or curvature premise.

Ordinary Lean/mathlib foundational dependencies (for example classical choice,
propositional extensionality and quotient soundness) are separate from these
mathematical imports. `BinaryPair/CoreAudit.lean` checks both groups against
explicit lists using `Lean.collectAxioms`, and rejects unexpected dependencies.
It also checks that the section and compactness theorems use at most the
two transfer results. `BinaryPair/AxiomAudit.lean` prints dependencies for
the full library and checks the allowed list for the numerical conclusions.

`IntervalCertificate.lean` contains the external certificate as rational data,
`decide +kernel` proofs for finite arithmetic, and a real interval
coverage argument. It does not assert the data enclose the actual derivative.
Its conditional bridge theorems retain analytic soundness as explicit arguments.
`DecimalBracket.lean` supplies boundary soundness and `Proposition3.lean`
supplies derivative soundness, using the real semantics theorem of
`CertificateExpr.lean`, the derivative identities in `CertificateFormula.lean`,
and checked rows in `CertificateBoundary.lean` and `CertificateRows*.lean`. The final `proposition3`
and `criticalIndex_decimal_bracket` have no extra numerical soundness hypothesis.

The evaluator's real interval operations and outward dyadic rounding are proved
in `CertificateInterval.lean`. `CertificateExponential.lean` uses mathlib's
Taylor remainder and inverse-exponential checks for log hints.
`CertificateSpecial.lean` proves the four relative series identities, derivatives,
and uniform polynomial tails. Each concrete row has a `by decide +kernel` field
checking only rational arithmetic. Python generates candidate data and rehearses
the calculation; it is not a trusted oracle in the Lean theorem statements.
The full Lean 4.19.0 build checked the partition, all 362 derivative
enclosures and four boundary enclosures. `BinaryPair.DecimalBracket` uses
the boundary rows and qualitative sign theorem. It can be checked separately
from the derivative row computations required by `BinaryPair.Proposition3`.

## Model conventions

`Pair` stores a probability `s` and row-error probabilities `c,d`, all in `[0,1]`.
Its posterior expectation is the actual two-atom expression
`q*f(u)+(1-q)*f(v)`, and `posterior_mean` derives that its mean is `s`.
Null-event posteriors use total real division. This does not change any expectation.

The real KL expression is used only with a nondegenerate reference input in
`Pair.sstar`; deterministic inputs explicitly have coefficient zero. If the
output is deterministic, every test input gives that same deterministic output,
so its numerator is zero with this convention. The `sSup` definition is tied to
Guo's theorems through the explicit declarations above.

`phiInv` is a real `sInf` of the level set on the decreasing branch. All uses of
its inverse laws require an admissible parameter and a value in `[0,1]`.
The explicit functions are total on the real line, but no analytic property
outside its specified interval is used.

## Scope

The two endpoint inputs of the KL supremum suffice to prove
`admissible_half_half` without any paper axioms. The two transfer results
then imply that each inner section contains 1/2. They also suffice for
attainment, monotonicity, right continuity and compactness of the feasible
region. The strict gap below two for a fixed sub-Shannon index follows
from closedness and the counterexample alone. No numerical table enters
these arguments. See [the counterexample derivation](Conjecture1.md)
and [the Hellinger comparison](HellingerEndpoint.md).

Sources: [Guo v1](https://arxiv.org/abs/2611.02392v1),
[Chen–Nair author version](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf).
