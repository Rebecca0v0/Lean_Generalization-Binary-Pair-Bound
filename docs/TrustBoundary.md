# Trust boundary

The sole information-theoretic/analytic external assumptions are the 18
`axiom` declarations in `BinaryPair/Trusted.lean`. These are imported mathematical
results, not a claim that corresponding Lean proofs have been checked.

| Namespace and declarations | Authorized source |
| --- | --- |
| `ChenNair.phi_mem`, `phi_zero`, `phi_half`, `phi_symm`, `phi_strictAnti`, `phi_two`, `phi_hellinger` | [5, Lemma 1 and §III], basic properties of the explicit family |
| `ChenNair.inv_mem`, `right_inverse`, `left_inverse` | [5, §III], inverse on the strictly decreasing branch `[0,1/2]`; ordinary inverse consequences of those properties |
| `ChenNair.lower_transfer` | [5, Lemma 2], after complementing Ψ to Φ; normalization/order from Lemma 1 |
| `ChenNair.upper_transfer` | [5, Lemma 4], with the same coordinate change |
| `Guo.sstar_mem` | [4, §2], range of the distribution-dependent KL coefficient |
| `Guo.sharp`, `sharp_eq_iff` | [4, Theorem 2.1], divided by `log 2` to express information in bits |
| `Guo.independent_sstar`, `dsbs_sstar` | [4, §§2,3,8], the independent and symmetric specializations |
| `Guo.z_channel` | [4, Lemma D.1], with strict input/channel hypotheses |

The square-root and logarithm calculations, the entire finite two-atom model,
the Hellinger identity, the scalar transfer proof, the cross-index composition,
the main new inequalities and their equality/optimality consequences are not
assumed. They have explicit proof scripts in this repository.

The lower and upper transfer axioms package complementary concavity together
with the source paper's endpoint and order properties. They are only for the
same-side index ranges; extending across index one is a new derived theorem.

No unrestricted `s* = eta iff s = s0` statement is imported. Guo's interior
hypotheses must not be dropped at deterministic or independent channels.

Ordinary Lean/mathlib foundational dependencies (for example classical choice,
propositional extensionality and quotient soundness) are separate from these
mathematical imports. `BinaryPair/AxiomAudit.lean` can display actual transitive
axiom dependencies after compilation; it was not run for this delivery.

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

## Remaining work

- Run elaboration and kernel checking if requested; static inspection cannot
  replace this step.
- Prove the analytic content of Proposition 3 (including behavior through α=1)
  or supply a certified interval proof. No numerical sampling result is an axiom.
- Formalize a corrected Section V-C expansion and the properly restricted
  distinguished-input results if those ancillary analyses are required.
- Any decimal root estimate, numerical threshold table or conjecture requires
  its own specification and proof. The present `Prop` definitions do not assert them.

Sources: [Guo v1](https://arxiv.org/abs/2611.02392v1),
[Chen–Nair author version](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf).
