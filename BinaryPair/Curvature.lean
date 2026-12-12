import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import BinaryPair.LocalAnalysis
import BinaryPair.Quadratic
import BinaryPair.SpatialContinuity

/-!
# Curvature of the actual Rényi Φ family

The derivatives are derived from the explicit real-power formula, not assumed.
At the center, the normalization Φα(1/2)=0 simplifies the real power
and gives κ_α = 4α log₂(α)/(α-1), with κ₁ = 4/log 2.
-/
namespace BinaryPair
noncomputable section
open Filter
open scoped Topology

def renyiSum (a p : ℝ) : ℝ := Real.rpow p a + Real.rpow (1 - p) a

def renyiSumFirst (a p : ℝ) : ℝ :=
  a * (Real.rpow p (a - 1) - Real.rpow (1 - p) (a - 1))

def renyiSumSecond (a p : ℝ) : ℝ :=
  a * (a - 1) * (Real.rpow p (a - 2) + Real.rpow (1 - p) (a - 2))

def renyiFirst (a p : ℝ) : ℝ :=
  a / (a - 1) * renyiExponent a *
    (Real.rpow (renyiSum a p) (renyiExponent a - 1) * renyiSumFirst a p)

def renyiSecond (a p : ℝ) : ℝ :=
  a / (a - 1) * renyiExponent a *
    Real.rpow (renyiSum a p) (renyiExponent a - 2) *
      ((renyiExponent a - 1) * (renyiSumFirst a p) ^ 2 +
        renyiSum a p * renyiSumSecond a p)

lemma renyiSum_pos (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < renyiSum a p := by
  exact add_pos (Real.rpow_pos_of_pos hp.1 a)
    (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) a)

lemma phi_of_ne_one (a : ℝ) (ha : a ≠ 1) :
    phi a = (fun p => 1 + a / (a - 1) *
      (Real.rpow (renyiSum a p) (renyiExponent a) - 1)) := by
  ext p
  simp only [phi, if_neg ha, renyiSum, renyiExponent]
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr (Ne.symm ha)]
  ring

lemma hasDerivAt_renyiSum (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (renyiSum a) (renyiSumFirst a p) p := by
  have hx := (hasDerivAt_id' p).rpow_const (p := a) (Or.inl (ne_of_gt hp.1))
  have hy := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).rpow_const
    (p := a) (Or.inl (ne_of_gt (sub_pos.mpr hp.2)))
  have h := hx.add hy
  change HasDerivAt (renyiSum a) _ p at h
  convert h using 1
  simp only [renyiSumFirst, Real.rpow_eq_pow]
  ring

lemma hasDerivAt_renyiSumFirst (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (renyiSumFirst a) (renyiSumSecond a p) p := by
  have hx := (hasDerivAt_id' p).rpow_const (p := a - 1) (Or.inl (ne_of_gt hp.1))
  have hy := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).rpow_const
    (p := a - 1) (Or.inl (ne_of_gt (sub_pos.mpr hp.2)))
  have h := (hx.sub hy).const_mul a
  change HasDerivAt (renyiSumFirst a) _ p at h
  have he : a - 1 - 1 = a - 2 := by ring
  convert h using 1
  simp only [renyiSumSecond, he, Real.rpow_eq_pow]
  ring

/-- First derivative of the actual family away from its separately defined
Shannon index. No new analytic hypothesis is hidden in the formula. -/
theorem hasDerivAt_phi {a p : ℝ} (ha : a ≠ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (phi a) (renyiFirst a p) p := by
  have hpow := (hasDerivAt_renyiSum a hp).rpow_const (p := renyiExponent a)
    (Or.inl (ne_of_gt (renyiSum_pos a hp)))
  have h := (hasDerivAt_const p (1 : ℝ)).add
    ((hpow.sub_const 1).const_mul (a / (a - 1)))
  change HasDerivAt (fun p => 1 + a / (a - 1) *
    (Real.rpow (renyiSum a p) (renyiExponent a) - 1)) _ p at h
  rw [← phi_of_ne_one a ha] at h
  convert h using 1
  simp only [renyiFirst, Real.rpow_eq_pow]
  ring

lemma renyi_rpow_step (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.rpow (renyiSum a p) (renyiExponent a - 1) =
      Real.rpow (renyiSum a p) (renyiExponent a - 2) * renyiSum a p := by
  simp only [Real.rpow_eq_pow]
  rw [show renyiExponent a - 1 = (renyiExponent a - 2) + 1 by ring,
    Real.rpow_add (renyiSum_pos a hp), Real.rpow_one]

lemma hasDerivAt_renyiFirst (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (renyiFirst a) (renyiSecond a p) p := by
  have hpow := (hasDerivAt_renyiSum a hp).rpow_const (p := renyiExponent a - 1)
    (Or.inl (ne_of_gt (renyiSum_pos a hp)))
  have h := (hpow.mul (hasDerivAt_renyiSumFirst a hp)).const_mul
    (a / (a - 1) * renyiExponent a)
  change HasDerivAt (renyiFirst a) _ p at h
  have he : renyiExponent a - 1 - 1 = renyiExponent a - 2 := by ring
  convert h using 1
  simp only [renyiSecond, he, ← Real.rpow_eq_pow, renyi_rpow_step a hp]
  ring

theorem deriv_phi {a p : ℝ} (ha : a ≠ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (phi a) p = renyiFirst a p := (hasDerivAt_phi ha hp).deriv

theorem hasDerivAt_deriv_phi {a p : ℝ} (ha : a ≠ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (phi a)) (renyiSecond a p) p := by
  apply (hasDerivAt_renyiFirst a hp).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
  exact deriv_phi ha hx

/-- The actual second derivative used in Section V-C. -/
theorem deriv2_phi {a p : ℝ} (ha : a ≠ 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (phi a)) p = renyiSecond a p := (hasDerivAt_deriv_phi ha hp).deriv

/-- The centered curvature κ from Section V-C. -/
def kappa (a : ℝ) : ℝ := deriv (deriv (phi a)) (1 / 2)

/-- The normalized curvature ratio from equation (17). -/
def curvatureRatio (a p : ℝ) : ℝ :=
  4 * p * (1 - p) * deriv (deriv (phi a)) p / kappa a

lemma renyiSumFirst_half (a : ℝ) : renyiSumFirst a (1 / 2) = 0 := by
  norm_num [renyiSumFirst]

lemma renyiSumSecond_half (a : ℝ) :
    renyiSumSecond a (1 / 2) = 4 * a * (a - 1) * renyiSum a (1 / 2) := by
  have hr : Real.rpow (1 / 2 : ℝ) (a - 2) = 4 * Real.rpow (1 / 2 : ℝ) a := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2) a 2, Real.rpow_two]
    ring
  unfold renyiSumSecond renyiSum
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, hr]
  ring

/-- The normalization proved at the balanced input determines the center power. -/
lemma renyi_center_power {a : ℝ} (ha0 : 0 < a) (ha : a ≠ 1) :
    Real.rpow (renyiSum a (1 / 2)) (renyiExponent a) = 1 / a := by
  have h := phi_half_formula ha0
  rw [phi_of_ne_one a ha] at h
  change 1 + a / (a - 1) *
    (Real.rpow (renyiSum a (1 / 2)) (renyiExponent a) - 1) = 0 at h
  apply (eq_div_iff (ne_of_gt ha0)).mpr
  field_simp [sub_ne_zero.mpr ha] at h
  rw [Real.rpow_eq_pow]
  linarith only [h]

/-- The center curvature is 4αv_α. -/
theorem kappa_of_ne_one {a : ℝ} (ha0 : 0 < a) (ha : a ≠ 1) :
    kappa a = 4 * a * renyiExponent a := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hS := renyiSum_pos a hp
  rw [kappa, deriv2_phi ha hp]
  unfold renyiSecond
  have hc : renyiSum a (1 / 2) ^ renyiExponent a = 1 / a := renyi_center_power ha0 ha
  simp only [renyiSumFirst_half, renyiSumSecond_half, Real.rpow_eq_pow,
    Real.rpow_sub hS (renyiExponent a) 2, Real.rpow_two, hc]
  field_simp [ne_of_gt ha0, ne_of_gt hS, sub_ne_zero.mpr ha]
  ring

theorem kappa_one : kappa 1 = 4 / Real.log 2 := by
  rw [kappa, deriv2_phi_one (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
  unfold shannonSecond
  have hl : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hl]
  ring

/-- The normalizing curvature is strictly positive at every positive index. -/
theorem kappa_pos {a : ℝ} (ha0 : 0 < a) : 0 < kappa a := by
  by_cases ha : a = 1
  · rw [ha, kappa_one]
    exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  · rw [kappa_of_ne_one ha0 ha]
    exact mul_pos (mul_pos (by norm_num) ha0) (renyiExponent_pos ha0 ha)

/-- Every normalized curvature ratio equals one at the balanced input. -/
theorem curvatureRatio_half {a : ℝ} (ha0 : 0 < a) : curvatureRatio a (1 / 2) = 1 := by
  unfold curvatureRatio
  change 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * kappa a / kappa a = 1
  field_simp [ne_of_gt (kappa_pos ha0)]
  ring

/-- The rational-real-power expression needed for the boundary analysis.
All derivative and center-normalization factors have already been discharged. -/
theorem curvatureRatio_formula {a p : ℝ} (ha0 : 0 < a) (ha : a ≠ 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio a p = p * (1 - p) / (a - 1) *
      Real.rpow (renyiSum a p) (renyiExponent a - 2) *
        ((renyiExponent a - 1) * a ^ 2 *
          (Real.rpow p (a - 1) - Real.rpow (1 - p) (a - 1)) ^ 2 +
          renyiSum a p * a * (a - 1) *
            (Real.rpow p (a - 2) + Real.rpow (1 - p) (a - 2))) := by
  unfold curvatureRatio
  rw [deriv2_phi ha hp, kappa_of_ne_one ha0 ha]
  unfold renyiSecond renyiSumFirst renyiSumSecond
  field_simp [ne_of_gt ha0, ne_of_gt (renyiExponent_pos ha0 ha), sub_ne_zero.mpr ha]
  ring

/-- The Shannon member has ratio one at every interior input, as noted after
(18). This is the necessary exception to the printed uniqueness statement. -/
theorem curvatureRatio_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio 1 p = 1 := by
  exact shannon_curvature_ratio hp

@[simp] lemma renyiExponent_two : renyiExponent 2 = 1 := by
  have hl : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  norm_num [renyiExponent, hl]

@[simp] theorem kappa_two : kappa 2 = 8 := by
  rw [kappa_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num), renyiExponent_two]
  norm_num

/-- The variance endpoint's second derivative is eight. -/
theorem deriv2_phi_two {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (phi 2)) p = 8 := by
  rw [deriv2_phi (by norm_num : (2 : ℝ) ≠ 1) hp]
  have hS := ne_of_gt (renyiSum_pos 2 hp)
  unfold renyiSecond renyiSumSecond
  rw [renyiExponent_two]
  norm_num [Real.rpow_neg_one, Real.rpow_zero]
  field_simp [hS]
  ring

/-- Equation (17) at the variance endpoint. -/
theorem curvatureRatio_two {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio 2 p = 4 * p * (1 - p) := by
  unfold curvatureRatio
  rw [deriv2_phi_two hp, kappa_two]
  ring

theorem curvatureRatio_two_le_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio 2 p ≤ 1 := by
  rw [curvatureRatio_two hp]
  nlinarith [sq_nonneg (2 * p - 1)]

/-- At α=2 the maximizer is indeed uniquely balanced. At α=1 the previous
`curvatureRatio_one` theorem shows why the same uniqueness statement fails. -/
theorem curvatureRatio_two_eq_one_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio 2 p = 1 ↔ p = 1 / 2 := by
  rw [curvatureRatio_two hp]
  constructor
  · intro h
    have hz : (2 * p - 1) * (2 * p - 1) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp hz with hzero | hzero <;> linarith
  · intro h
    rw [h]
    norm_num

theorem curvatureRatio_two_maximum :
    IsGreatest {z : ℝ | ∃ p ∈ Set.Ioo (0 : ℝ) 1, z = curvatureRatio 2 p} 1 := by
  constructor
  · exact ⟨1 / 2, by norm_num, (curvatureRatio_half (by norm_num : (0 : ℝ) < 2)).symm⟩
  · rintro z ⟨p, hp, rfl⟩
    exact curvatureRatio_two_le_one hp

theorem curvatureRatio_one_maximum :
    IsGreatest {z : ℝ | ∃ p ∈ Set.Ioo (0 : ℝ) 1, z = curvatureRatio 1 p} 1 := by
  constructor
  · exact ⟨1 / 2, by norm_num, (curvatureRatio_one (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).symm⟩
  · rintro z ⟨p, hp, rfl⟩
    exact le_of_eq (curvatureRatio_one hp)

end
end BinaryPair
