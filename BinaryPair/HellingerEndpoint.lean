import BinaryPair.KLBasic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two scalar estimates for the Hellinger endpoint

The constant in the logarithm estimate is attained at x = 1. The same
constant controls the loss from a nonuniform input in the KL comparison.
-/

namespace BinaryPair

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- A quadratic lower bound for the gap between the logarithm and its
tangent at one, valid on both sides of the point of tangency. -/
theorem log_remainder_lower {x : ℝ} (hx : x ∈ Set.Ioc (-1) 1) :
    (1 - Real.log 2) * x ^ 2 ≤ x - Real.log (1 + x) := by
  let k := 1 - Real.log 2
  have hk : 0 ≤ k := sub_nonneg.mpr log_two_le_one
  have hk' : 2 * k ≤ 1 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    unfold k
    linarith
  let g := fun y : ℝ => y - Real.log (1 + y) - k * y ^ 2
  let d := fun y : ℝ => y * (1 - 2 * k * (1 + y)) / (1 + y)
  have hd (y : ℝ) (hy : -1 < y) : HasDerivAt g (d y) y := by
    have hn : 1 + y ≠ 0 := by linarith
    have h := hasDerivAt_id' y
    convert (h.sub ((h.const_add 1).log hn)).sub ((h.pow 2).const_mul k) using 1
    norm_num [d]
    field_simp [hn]
    ring
  have slope {a b : ℝ} (ha : -1 < a) (hab : a < b) :
      ∃ c ∈ Set.Ioo a b, d c = (g b - g a) / (b - a) :=
    exists_hasDerivAt_eq_slope g d hab
      (fun y hy => (hd y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (ha.trans hy.1))
  have h0 : g 0 = 0 := by simp [g]
  have h1 : g 1 = 0 := by norm_num [g, k]
  suffices 0 ≤ g x from sub_nonneg.mp this
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · obtain ⟨y, hy, h⟩ := slope hx.1 hneg
    have hd' : d y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hy.2.le (by nlinarith [hy.2]))
      (by linarith [hx.1, hy.1])
    rw [h, h0, div_le_iff₀ (sub_pos.mpr hneg)] at hd'
    linarith
  · rw [hzero, h0]
  rcases hx.2.eq_or_lt with he | hlt
  · rw [he, h1]
  -- To the left of the turning point compare with zero, to the right with one.
  rcases le_total (2 * k * (1 + x)) 1 with hle | hge
  · obtain ⟨y, hy, h⟩ := slope (by norm_num) hpos
    have hd' : 0 ≤ d y := div_nonneg
      (mul_nonneg hy.1.le (by nlinarith [hy.2])) (by linarith [hy.1])
    rw [h, h0, le_div_iff₀ (sub_pos.mpr hpos)] at hd'
    linarith
  · obtain ⟨y, hy, h⟩ := slope hx.1 hlt
    have hd' : d y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hpos.trans hy.1).le (by nlinarith [hy.1]))
      (by linarith [hpos, hy.1])
    rw [h, h1, div_le_iff₀ (sub_pos.mpr hlt)] at hd'
    linarith

/-- Bound the normalization for an interior input by an affine function
of its squared bias. -/
theorem hellinger_constant_upper {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    -Real.sqrt (s * (1 - s)) * Real.log (s * (1 - s)) ≤
      Real.log 2 + (1 - Real.log 2) * (1 - 2 * s) ^ 2 := by
  let r := Real.sqrt (s * (1 - s))
  have hp : 0 < s * (1 - s) := mul_pos hs.1 (sub_pos.mpr hs.2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r ^ 2 = s * (1 - s) := Real.sq_sqrt hp.le
  have hle : 2 * r ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * s)]
  have hb : 1 - 2 * r ≤ (1 - 2 * s) ^ 2 := by nlinarith
  have hlog : Real.log (s * (1 - s)) = 2 * Real.log r := by
    rw [← hr2, Real.log_pow]
    norm_num
  have h := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2 * r)) (by positivity : 0 ≤ 2 * r)
  rw [mul_sub, mul_inv_cancel₀ (by positivity : 2 * r ≠ 0),
    Real.log_mul (by norm_num) hr.ne'] at h
  change -r * Real.log (s * (1 - s)) ≤ _
  rw [hlog]
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr log_two_le_one)]

end BinaryPair
