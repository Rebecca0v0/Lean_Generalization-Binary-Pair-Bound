import BinaryPair.Functions

/-! Elementary properties of the concrete Bernoulli divergence. -/

namespace BinaryPair

private lemma kl_term_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he, zero_mul]
    linarith
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hp hy)) hp.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at h

/-- Nonnegativity of the concrete divergence, for an interior reference law. -/
theorem bernoulliKL_nonneg {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Ioo 0 1) :
    0 ≤ bernoulliKL x y := by
  unfold bernoulliKL
  linarith [kl_term_lower hx.1 hy.1,
    kl_term_lower (sub_nonneg.mpr hx.2) (sub_pos.mpr hy.2)]

/-- The diagonal divergence vanishes, including deterministic laws. -/
theorem bernoulliKL_self (x : ℝ) : bernoulliKL x x = 0 := by
  have term (p : ℝ) : p * Real.log (p / p) = 0 := by
    by_cases hp : p = 0
    · rw [hp, zero_mul]
    · rw [div_self hp, Real.log_one, mul_zero]
  rw [bernoulliKL, term, term, add_zero]

end BinaryPair
