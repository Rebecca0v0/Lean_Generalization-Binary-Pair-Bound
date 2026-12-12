import BinaryPair.ChannelCoefficient

/-!
# Chi-square mutual information for binary pairs

Corollary 1 in Pearson divergence coordinates. Each cell compares the joint
mass to the product of its marginals. A zero product mass forces zero joint
mass, so Lean's total division implements the convention of omitting that cell.
-/

namespace BinaryPair
namespace Pair

/-- Pearson χ² divergence of the joint law from the product law. The first
two cells belong to the output of mass `q`, and the other two to its complement. -/
noncomputable def chiSquare (B : Pair) : ℝ :=
  (B.s * (1 - B.d) - B.q * B.s) ^ 2 / (B.q * B.s) +
  ((1 - B.s) * B.c - B.q * (1 - B.s)) ^ 2 / (B.q * (1 - B.s)) +
  (B.s * B.d - (1 - B.q) * B.s) ^ 2 / ((1 - B.q) * B.s) +
  ((1 - B.s) * (1 - B.c) - (1 - B.q) * (1 - B.s)) ^ 2 /
    ((1 - B.q) * (1 - B.s))

private lemma chiSquare_cell (w p s : ℝ) :
    (w * p - w * s) ^ 2 / (w * s) = w * (p - s) ^ 2 / s := by
  by_cases hw : w = 0
  · simp [hw]
  rw [← mul_sub, mul_pow, sq w, mul_assoc, mul_div_mul_left _ _ hw]

/-- Normalization by the input variance, including deterministic inputs. -/
theorem chiSquare_eq_variance_div (B : Pair) :
    B.chiSquare = B.variance / (B.s * (1 - B.s)) := by
  have split : B.chiSquare = B.variance / B.s + B.variance / (1 - B.s) := by
    unfold chiSquare variance expect
    rw [← B.weighted_u, ← B.weighted_one_sub_u, ← B.weighted_v, ← B.weighted_one_sub_v]
    simp only [chiSquare_cell]
    ring
  rw [split]
  by_cases hs : B.s = 0
  · simp [B.variance_rational, hs]
  by_cases hs' : 1 - B.s = 0
  · simp [B.variance_rational, hs']
  field_simp [hs, hs'] <;> ring

/-- For binary pairs the divergence equals the squared maximal correlation
in the channel coordinates of Section VI-A. -/
theorem chiSquare_eq_localCoefficient (B : Pair) :
    B.chiSquare = B.localCoefficient := by
  rw [B.chiSquare_eq_variance_div, B.variance_rational, div_right_comm]
  unfold localCoefficient
  congr 1
  by_cases hs : B.s = 0
  · simp [hs]
  by_cases hs' : 1 - B.s = 0
  · simp [hs']
  field_simp [hs, hs'] <;> ring

/-- The multiplication form avoids any cancellation at deterministic inputs. -/
theorem variance_eq_mul_chiSquare (B : Pair) :
    B.variance = B.s * (1 - B.s) * B.chiSquare := by
  rw [B.variance_rational, B.chiSquare_eq_localCoefficient]
  unfold localCoefficient
  ring

/-- The zero convention for null cells preserves detection of independence. -/
theorem chiSquare_eq_zero_iff (B : Pair) : B.chiSquare = 0 ↔ B.independent := by
  rw [B.chiSquare_eq_localCoefficient, localCoefficient]
  constructor
  · intro h
    have hcov : B.s * (1 - B.s) * B.k = 0 := by
      rcases div_eq_zero_iff.mp h with hnum | hden
      · apply sq_eq_zero_iff.mp
        linear_combination B.s * (1 - B.s) * hnum
      · rcases mul_eq_zero.mp hden with hq | hq
        · rw [← B.weighted_center_u, hq, zero_mul]
        · have h := B.weighted_center_v
          rw [hq, zero_mul] at h
          exact neg_eq_zero.mp h.symm
    rcases mul_eq_zero.mp hcov with hs | hk
    · rcases mul_eq_zero.mp hs with hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inl (sub_eq_zero.mp hs).symm)
    · exact Or.inr (Or.inr hk)
  · rintro (h | h | h) <;> simp [h]

end Pair

/-- Corollary 1 as an upper bound on χ² mutual information. -/
theorem chiSquare_bound (B : Pair) :
    B.chiSquare ≤ B.sstar / (4 * B.s * (1 - B.s)) := by
  rw [mul_assoc, div_mul_eq_div_div, B.chiSquare_eq_variance_div]
  exact div_le_div_of_nonneg_right (variance_bound B)
    (mul_nonneg B.hs.1 (sub_nonneg.mpr B.hs.2))

/-- The complete equality cases, including all degenerate laws. -/
theorem chiSquare_eq_iff (B : Pair) :
    B.chiSquare = B.sstar / (4 * B.s * (1 - B.s)) ↔ B.independent ∨ B.dsbs := by
  rw [mul_assoc, div_mul_eq_div_div, B.chiSquare_eq_variance_div]
  by_cases h : B.s * (1 - B.s) = 0
  · have hi : B.independent := by
      rcases mul_eq_zero.mp h with hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inl (by linarith))
    simp [h, hi]
  rw [div_left_inj' h, variance_eq_iff]

/-- The weighted bound is attained by a DSBS at every KL budget in [0,1]. -/
theorem weighted_chiSquare_maximum {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsGreatest {z : ℝ | ∃ B : Pair, B.sstar ≤ t ∧ z = B.s * (1 - B.s) * B.chiSquare}
      (t / 4) := by
  simp only [← Pair.variance_eq_mul_chiSquare]
  constructor
  · refine ⟨extremizer t ht, (extremizer_sstar t ht).le, ?_⟩
    have h := (variance_eq_iff _).mpr (Or.inr (extremizer_dsbs t ht))
    rw [extremizer_sstar] at h
    exact h.symm
  · rintro z ⟨B, hB, rfl⟩
    exact (variance_bound B).trans (by linarith)

end BinaryPair
