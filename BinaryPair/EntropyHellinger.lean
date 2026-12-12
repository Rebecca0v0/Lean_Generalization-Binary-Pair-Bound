import BinaryPair.Functions
import BinaryPair.HellingerShape
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Binary entropy and the Hellinger factor

For x = 2p on the lower half of the probability interval the difference,
in nats, has second derivative (r - log 2)/r³ with r = √(x(2-x)).
Since r is increasing there, the curvature can change sign only once.
-/

namespace BinaryPair
noncomputable section
namespace EntropyHellinger

private def radius (x : ℝ) := Real.sqrt (x * (2 - x))

private def gap (x : ℝ) :=
  Real.log 2 * radius x + x / 2 * Real.log (x / 2) +
    (1 - x / 2) * Real.log (1 - x / 2)

private def slope (x : ℝ) :=
  Real.log 2 * ((1 - x) / radius x) + (Real.log (x / 2) - Real.log (1 - x / 2)) / 2

private def curvature (x : ℝ) := (radius x - Real.log 2) / radius x ^ 3

private lemma radicand_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 0 < x * (2 - x) :=
  mul_pos hx.1 (by linarith [hx.2])

private lemma radius_deriv {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt radius ((1 - x) / radius x) x := by
  have h := hasDerivAt_id' x
  convert (h.mul (h.const_sub 2)).sqrt (radicand_pos hx).ne' using 1
  unfold radius
  ring

private lemma gap_deriv (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt gap (slope x) x := by
  have hp : x / 2 ≠ 0 := by linarith [hx.1]
  have hq : 1 - x / 2 ≠ 0 := by linarith [hx.2]
  have h := (hasDerivAt_id' x).div_const 2
  have ha := (Real.hasDerivAt_mul_log hp).comp x h
  have hb := (Real.hasDerivAt_mul_log hq).comp x (h.const_sub 1)
  convert (((radius_deriv hx).const_mul (Real.log 2)).add ha).add hb using 1
  unfold slope
  ring

private lemma slope_deriv (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt slope (curvature x) x := by
  have hr : 0 < radius x := Real.sqrt_pos.mpr (radicand_pos hx)
  have hrsq : radius x ^ 2 = x * (2 - x) := Real.sq_sqrt (radicand_pos hx).le
  have hroot : HasDerivAt (fun z => (1 - z) / radius z) (-1 / radius x ^ 3) x := by
    convert ((hasDerivAt_id' x).const_sub 1).div (radius_deriv hx) hr.ne' using 1
    field_simp [hr.ne']
    linear_combination radius x ^ 3 * hrsq
  have hlog : HasDerivAt (fun z : ℝ => (Real.log (z / 2) - Real.log (1 - z / 2)) / 2)
      (1 / radius x ^ 2) x := by
    have h := (hasDerivAt_id' x).div_const 2
    have hp : x / 2 ≠ 0 := by linarith [hx.1]
    have hq : 1 - x / 2 ≠ 0 := by linarith [hx.2]
    convert ((h.log hp).sub ((h.const_sub 1).log hq)).div_const 2 using 1
    rw [hrsq]
    field_simp [hx.1.ne', hq, show 2 - x ≠ 0 by linarith [hx.2]]
  convert (hroot.const_mul (Real.log 2)).add hlog using 1
  unfold curvature
  field_simp [hr.ne']
  ring

private lemma gap_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ gap x := by
  have hc : Continuous gap := by
    have hp : Continuous (fun x : ℝ => x / 2) := continuous_id.div_const 2
    have hr : Continuous radius := (continuous_id.mul (continuous_const.sub continuous_id)).sqrt
    exact ((continuous_const.mul hr).add (Real.continuous_mul_log.comp hp)).add
      (Real.continuous_mul_log.comp (continuous_const.sub hp))
  apply nonneg_of_curvature_crossing hc.continuousOn gap_deriv slope_deriv _ _ _ _ hx
  · norm_num [gap, radius]
  · rw [gap, radius, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num, one_div, Real.log_inv]
    norm_num
    ring
  · norm_num [slope]
  · intro u hu v hv h
    have hm : radius u ≤ radius v := by
      apply Real.sqrt_le_sqrt
      linarith [mul_nonneg (sub_nonneg.mpr hv.1.le)
        (show 0 ≤ 2 - u - v by linarith [hu.2, hv.2])]
    have hu' : 0 < radius u := Real.sqrt_pos.mpr (radicand_pos ⟨hu.1, hu.2.le⟩)
    have hs : 0 < radius u - Real.log 2 :=
      (div_pos_iff_of_pos_right (pow_pos hu' 3)).mp h
    exact div_nonneg (by linarith) (pow_nonneg (hu'.le.trans hm) _)

private lemma lower_half {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) :
    binaryEntropy p ≤ 2 * Real.sqrt (p * (1 - p)) := by
  have h := gap_nonneg (show 2 * p ∈ Set.Icc (0 : ℝ) 1 by
    constructor <;> linarith [hp.1, hp.2])
  have hr : radius (2 * p) = 2 * Real.sqrt (p * (1 - p)) := by
    rw [radius, show 2 * p * (2 - 2 * p) = 2 ^ 2 * (p * (1 - p)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
  rw [gap, hr, show 2 * p / 2 = p by ring] at h
  unfold binaryEntropy
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith

end EntropyHellinger

/-- Binary entropy in bits is bounded by the Hellinger factor, including
deterministic distributions. -/
theorem binaryEntropy_le_hellinger {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    binaryEntropy p ≤ 2 * Real.sqrt (p * (1 - p)) := by
  rcases le_total p (1 / 2) with h | h
  · exact EntropyHellinger.lower_half ⟨hp.1, h⟩
  · have hb := EntropyHellinger.lower_half
      (show 1 - p ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨sub_nonneg.mpr hp.2, by linarith⟩)
    simpa only [binaryEntropy, sub_sub_cancel, mul_comm (1 - p) p, add_comm] using hb

end
end BinaryPair
