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
`BinaryPair/AxiomAudit.lean` prints dependencies for the full library.

`IntervalCertificate.lean` contains the external certificate as rational data,
`decide +kernel` proofs for finite arithmetic, and a real interval
coverage argument. It does not assert the data enclose the actual derivative.
Its conditional bridge theorems retain analytic soundness as explicit arguments.
`Proposition3.lean` now supplies both arguments, using the real semantics theorem
of `CertificateExpr.lean`, the derivative identities in `CertificateFormula.lean`,
and the finite checked rows in `CertificateReplay.lean`. The final `proposition3`
and `criticalIndex_decimal_bracket` have no extra numerical soundness hypothesis.

The evaluator's real interval operations and outward dyadic rounding are proved
in `CertificateInterval.lean`. `CertificateExponential.lean` uses mathlib's
Taylor remainder and inverse-exponential checks for log hints.
`CertificateSpecial.lean` proves the four relative series identities, derivatives,
and uniform polynomial tails. Each concrete row has a plain `by decide` field
checking only rational arithmetic. Python generates candidate data and rehearses
the calculation; it is not a trusted oracle in the Lean theorem statements.
Lean 4.19.0 has checked `BinaryPair.Core`, `BinaryPair/CoreAudit.lean`, and
`BinaryPair.IntervalCertificate`. The last of these verifies the rational
partition and recorded signs. The separate analytic replay of every cell
is outside the core audit.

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

The critical inner index describes a downward-closed set in the specified
parameter interval. Attainment is conditional on nonemptiness. Computed values
in the paper's numerical tables have no role in this argument.
See [the counterexample derivation](Conjecture1.md).

Sources: [Guo v1](https://arxiv.org/abs/2611.02392v1),
[Chen–Nair author version](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf).
