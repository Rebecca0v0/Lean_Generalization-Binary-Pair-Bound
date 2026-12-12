import BinaryPair.Functions

/-!
# Elementary identities for the Rényi family

Normalization, symmetry and the two algebraic endpoints follow directly
from the concrete definitions. For the quadratic member the inverse uses
the decreasing branch, including both endpoints of the unit interval.
-/

namespace BinaryPair

theorem phi_zero_formula {a : ℝ} (ha : 0 < a) : phi a 0 = 1 := by
  by_cases h : a = 1
  · simp [h, binaryEntropy]
  · simp [phi, h, Real.rpow_eq_pow, Real.zero_rpow ha.ne']

theorem phi_symm_formula (a p : ℝ) : phi a (1 - p) = phi a p := by
  simp only [phi, binaryEntropy, sub_sub_cancel, add_comm]

/-- At the balanced input the inner sum is 2^(1-a), so its outer power
is 1/a. The Shannon case follows separately by evaluating the logarithms. -/
theorem phi_half_formula {a : ℝ} (ha : 0 < a) : phi a (1 / 2) = 0 := by
  have h2 : 0 < (2 : ℝ) := by norm_num
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hh : 1 - 1 / 2 = (1 / 2 : ℝ) := by norm_num
  by_cases h : a = 1
  · rw [h, phi_one, binaryEntropy, hh, one_div, Real.log_inv]
    field_simp [hlog]
    <;> ring
  have hsum : (1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ a = (2 : ℝ) ^ (1 - a) := by
    rw [Real.div_rpow zero_le_one h2.le, Real.one_rpow, Real.rpow_sub h2, Real.rpow_one]
    ring
  have hexp : Real.log 2 * ((1 - a) * (Real.log a / Real.log 2 / (a - 1))) =
      -Real.log a := by
    field_simp [hlog, sub_ne_zero.mpr h]
    <;> ring
  simp only [phi, if_neg h, Real.rpow_eq_pow, hh, hsum]
  rw [← Real.rpow_mul h2.le, Real.rpow_def_of_pos h2, hexp, Real.exp_neg, Real.exp_log ha]
  field_simp [ha.ne', sub_ne_zero.mpr h.symm]
  <;> ring

/-- At index one half the exponent is two. Both square roots are valid
at deterministic input probabilities as well. -/
theorem phi_hellinger_formula {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    phi (1 / 2) p = 1 - 2 * Real.sqrt (p * (1 - p)) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hexp : Real.log (1 / 2) / Real.log 2 / (1 / 2 - 1) = 2 := by
    rw [one_div, Real.log_inv, neg_div, div_self hlog]
    norm_num
  have hcoeff : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  simp only [phi, if_neg (by norm_num : (1 / 2 : ℝ) ≠ 1), hexp, hcoeff, Real.rpow_eq_pow,
    Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul hp.1, add_sq, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  ring

/-- At index two the outer real exponent is one. -/
theorem phi_two_formula (p : ℝ) : phi 2 p = (2 * p - 1) ^ 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hexp : (Real.log 2 / Real.log 2) / (2 - 1) = 1 := by
    rw [div_self hlog]
    norm_num
  simp only [phi, if_neg (by norm_num : (2 : ℝ) ≠ 1), hexp, Real.rpow_eq_pow,
    Real.rpow_one, Real.rpow_two]
  norm_num <;> ring

/-- The specified inverse is the least solution on the left half-interval. -/
theorem phiInv_two_formula {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    phiInv 2 t = (1 - Real.sqrt t) / 2 := by
  unfold phiInv
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨profile_input_mem ht, ?_⟩
    rw [phi_two_formula, show 2 * ((1 - Real.sqrt t) / 2) - 1 = -Real.sqrt t by ring,
      neg_sq, Real.sq_sqrt ht.1]
  · rintro p ⟨hp, he⟩
    have h := congrArg Real.sqrt he
    rw [phi_two_formula, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (by linarith [hp.2] : 2 * p - 1 ≤ 0)] at h
    linarith

end BinaryPair
