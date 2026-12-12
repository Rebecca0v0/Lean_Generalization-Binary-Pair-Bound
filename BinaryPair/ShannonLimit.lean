import BinaryPair.Quadratic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The removable Shannon limit

Write L(a) = log(p^a + (1-p)^a). Factor the quotient at a = 1 using
continuous divided differences of log, L and exp. This also works when
L(a) vanishes, since dslope supplies the derivative on the diagonal.
-/

namespace BinaryPair.ChenNair
open Filter Topology

private theorem power_deriv_one {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (fun a : ℝ => p ^ a) (p * Real.log p) 1 := by
  rcases hp.eq_or_lt with h | h
  · subst p
    rw [zero_mul]
    apply (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    exact Real.zero_rpow (ne_of_gt ha)
  · simpa only [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow h 1).hasDerivAt

/-- Continuity in the outer index at one, including the endpoint laws. -/
theorem phi_continuousAt_one {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ContinuousAt (fun a : ℝ => phi a p) 1 := by
  let S := fun a : ℝ => p ^ a + (1 - p) ^ a
  let L := fun a => Real.log (S a)
  let v := fun a : ℝ => dslope Real.log 1 a / Real.log 2
  have hS : S 1 = 1 := by simp [S]
  have hL : L 1 = 0 := by simp only [L, hS, Real.log_one]
  have hD : HasDerivAt S (p * Real.log p + (1 - p) * Real.log (1 - p)) 1 :=
    (power_deriv_one hp.1).add (power_deriv_one (sub_nonneg.mpr hp.2))
  have hDL : HasDerivAt L (p * Real.log p + (1 - p) * Real.log (1 - p)) 1 := by
    simpa only [hS, div_one] using hD.log (by rw [hS]; norm_num)
  have hv : ContinuousAt v 1 :=
    (continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)).div_const _
  have hx : ContinuousAt (fun a => L a * v a) 1 := hDL.continuousAt.mul hv
  have he : ContinuousAt (dslope Real.exp 0) (L 1 * v 1) := by
    rw [hL, zero_mul]
    exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  have hc : ContinuousAt (fun a : ℝ => 1 + a * dslope Real.exp 0 (L a * v a) *
      (dslope L 1 a * v a)) 1 :=
    continuousAt_const.add ((continuousAt_id.mul (he.comp_of_eq hx rfl)).mul
      ((continuousAt_dslope_same.mpr hDL.differentiableAt).mul hv))
  apply hc.congr
  filter_upwards [hD.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (show 0 < S 1 by rw [hS]; norm_num))] with a ha
  have hpos : 0 < S a := ha
  by_cases h : a = 1
  · subst a
    rw [hL, zero_mul, dslope_same, Real.deriv_exp, Real.exp_zero, dslope_same, hDL.deriv,
      phi_one, binaryEntropy]
    simp only [v, dslope_same, Real.deriv_log, inv_one]
    ring
  have hv' : (Real.log a / Real.log 2) / (a - 1) = v a := by
    unfold v
    rw [dslope_of_ne _ h, slope_def_field, Real.log_one, sub_zero]
    ring
  simp only [phi, if_neg h, Real.rpow_eq_pow, hv']
  change _ = 1 - a / (1 - a) * ((S a) ^ (v a) - 1)
  rw [Real.rpow_def_of_pos hpos]
  have hproduct : L a * v a * dslope Real.exp 0 (L a * v a) =
      Real.exp (L a * v a) - 1 := by
    simpa only [sub_zero, smul_eq_mul, Real.exp_zero] using
      sub_smul_dslope Real.exp 0 (L a * v a)
  change _ = 1 - a / (1 - a) * (Real.exp (L a * v a) - 1)
  rw [← hproduct, dslope_of_ne L h, slope_def_field, hL, sub_zero]
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]
  ring

end BinaryPair.ChenNair
