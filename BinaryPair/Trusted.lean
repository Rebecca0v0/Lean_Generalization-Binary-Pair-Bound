import BinaryPair.Inverse
import BinaryPair.KLRange
import BinaryPair.Transfer

/-!
# Explicit trust boundary

Only results of the two references authorized by the user occur as axioms here.
No theorem of the new manuscript, numerical claim, or conjecture is an axiom.
The two analytic assumptions are the same-side transfer theorems from [5].
The range and inverse laws are proved in Inverse.lean, and the KL range
is proved by data processing in KLRange.lean.

[4] Q. Guo, arXiv:2611.02392v1 (2026).
[5] Z. Chen and C. Nair, ISIT 2024, extended author version,
    https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf.
-/
namespace BinaryPair

namespace ChenNair

/-- [5, Lemma 2], in complementary Phi coordinates, with the normalization
and strict monotonicity supplied by [5, Lemma 1 and §III]. -/
axiom lower_transfer {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
  TransferMap (transport a b)

/-- [5, Lemma 4], with the same change of coordinates and normalization. -/
axiom upper_transfer {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
  TransferMap (transport a b)

end ChenNair

namespace Guo

/-- [4, §2], range of the KL contraction coefficient. -/
theorem sstar_mem (B : Pair) : B.sstar ∈ Set.Icc 0 1 := sstar_mem_formula B

/-- [4, Theorem 2.1], in bits and posterior-entropy notation. -/
axiom sharp (B : Pair) : B.entropy (phi 1) ≤ profile 1 B.sstar
axiom sharp_eq_iff (B : Pair) :
  B.entropy (phi 1) = profile 1 B.sstar ↔ B.independent ∨ B.dsbs

/-- Direct consequence of the KL quotient definition. -/
theorem independent_sstar (B : Pair) (h : B.independent) : B.sstar = 0 :=
  independent_sstar_formula B h

/-- The DSBS specialization follows from the equality case at the Shannon
index and injectivity of the decreasing branch. -/
theorem dsbs_sstar (B : Pair) (h : B.dsbs) : B.sstar = (1 - 2 * B.c) ^ 2 := by
  have he := (sharp_eq_iff B).mpr (Or.inr h)
  rw [B.dsbs_entropy h (phi 1) (fun p _ => phi_symm_formula 1 p)
      (phi_half_formula zero_lt_one), profile] at he
  have hp := profile_input_mem (sstar_mem B)
  have hs := Real.sq_sqrt (sstar_mem B).1
  by_cases hc : B.c ≤ 1 / 2
  · have harg := (ChenNair.phi_strictAnti zero_lt_one).injOn ⟨B.hc.1, hc⟩ hp he
    rw [harg]
    convert hs.symm using 1
    ring
  · have hmem : 1 - B.c ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨sub_nonneg.mpr B.hc.2, by linarith⟩
    have harg := (ChenNair.phi_strictAnti zero_lt_one).injOn hmem hp
      ((phi_symm_formula 1 B.c).trans he)
    have hroot : 1 - 2 * B.c = -Real.sqrt B.sstar := by linarith
    rw [hroot, neg_sq, hs]

/-- [4, Lemma D.1]; both input and nontrivial Z-channel hypotheses retained. -/
axiom z_channel (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    (hc : B.c ∈ Set.Ioo 0 1) (hd : B.d = 0) :
  B.sstar = Real.log B.q / Real.log B.s

/-- [4, §4.2, equations (4.3)--(4.4) and the following tangent argument].
The original interior/positive-slope hypotheses are retained verbatim. -/
axiom interior_channel (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    (hc : 0 < B.c) (hd : 0 < B.d) (hcd : B.c + B.d < 1) :
  B.sstar ≤ B.eta ∧
    (B.sstar = B.eta ↔ B.s =
      Real.sqrt (B.c * (1 - B.c)) /
        (Real.sqrt (B.c * (1 - B.c)) + Real.sqrt (B.d * (1 - B.d))))

end Guo
end BinaryPair
