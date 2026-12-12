import BinaryPair.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Exact scalar calculations for Proposition 2 of the supplied manuscript.

The numerical values and the decimal percentage play no role in these proofs.
These lemmas are independent of the trusted Guo and Chen--Nair interfaces.
The conversion from a channel to these scalars is handled separately.
-/

namespace BinaryPair

theorem sqrt_two_bounds :
    1 < Real.sqrt (2 : ℝ) ∧ Real.sqrt (2 : ℝ) < 3 / 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

/-- The exact strict inequality underlying the Hellinger counterexample. -/
theorem hellinger_counterexample_radicals :
    1 - 1 / Real.sqrt (2 : ℝ) <
      1 - Real.sqrt (Real.sqrt (2 : ℝ) - 1) := by
  have hr := Real.sqrt_nonneg (2 : ℝ)
  have hrpos : 0 < Real.sqrt (2 : ℝ) := by
    linarith [sqrt_two_bounds.1]
  have hr2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have harg : 0 ≤ Real.sqrt (2 : ℝ) - 1 := by
    linarith [sqrt_two_bounds.1]
  have ht := Real.sqrt_nonneg (Real.sqrt (2 : ℝ) - 1)
  have ht2 := Real.sq_sqrt harg
  have hprod_sq :
      (Real.sqrt (Real.sqrt (2 : ℝ) - 1) * Real.sqrt (2 : ℝ)) ^ 2 < 1 := by
    calc
      (Real.sqrt (Real.sqrt (2 : ℝ) - 1) * Real.sqrt (2 : ℝ)) ^ 2 =
          (Real.sqrt (Real.sqrt (2 : ℝ) - 1)) ^ 2 * (Real.sqrt (2 : ℝ)) ^ 2 :=
        mul_pow _ _ _
      _ = 2 * (Real.sqrt (2 : ℝ) - 1) := by rw [ht2, hr2]; ring
      _ < 1 := by linarith [sqrt_two_bounds.2]
  have hprod :
      Real.sqrt (Real.sqrt (2 : ℝ) - 1) * Real.sqrt (2 : ℝ) < 1 := by
    by_contra h
    have hle : 1 ≤ Real.sqrt (Real.sqrt (2 : ℝ) - 1) * Real.sqrt (2 : ℝ) :=
      le_of_not_gt h
    have hsq := mul_le_mul hle hle (show (0 : ℝ) ≤ 1 by norm_num)
      (mul_nonneg ht hr)
    nlinarith
  have hsmall : Real.sqrt (Real.sqrt (2 : ℝ) - 1) < 1 / Real.sqrt (2 : ℝ) :=
    (lt_div_iff₀ hrpos).mpr hprod
  linarith

/-- Guo's Z-channel logarithmic expression specializes exactly to `1/2`. -/
theorem counterexample_log_ratio :
    Real.log (1 / Real.sqrt (2 : ℝ)) / Real.log (1 / (2 : ℝ)) = 1 / 2 := by
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  simp only [one_div, Real.log_inv]
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hlog] <;> ring

/-- The output mass of the concrete Z-channel in Proposition 2. -/
theorem counterexample_output_mass :
    (Real.sqrt (2 : ℝ) - 1) + (1 - (Real.sqrt (2 : ℝ) - 1)) * (1 / 2) =
      1 / Real.sqrt (2 : ℝ) := by
  have hrpos : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply (eq_div_iff (ne_of_gt hrpos)).mpr
  nlinarith

end BinaryPair
