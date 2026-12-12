import BinaryPair.Curvature

/-! The lower-index curvature singularity in Section V-C. The normalization
is computed from the actual family; no boundary asymptotic is an axiom. -/
namespace BinaryPair
noncomputable section
open Filter Topology

/-- A continuous expression for p^(1-a) times the curvature ratio. Negative
powers of p have been eliminated, so the boundary value is accessible. -/
def scaledCurvature (a p : ℝ) : ℝ :=
  a * (1 - p) * Real.rpow (renyiSum a p) (renyiExponent a - 2) *
    (renyiSum a p * (1 + Real.rpow p (2 - a) * Real.rpow (1 - p) a / (1 - p) ^ 2) +
      a * (renyiExponent a - 1) / (a - 1) *
        (Real.rpow p a - 2 * p * Real.rpow (1 - p) a / (1 - p) +
          Real.rpow p (2 - a) * (Real.rpow (1 - p) a) ^ 2 / (1 - p) ^ 2))

theorem curvatureRatio_scaled {a p : ℝ} (ha0 : 0 < a) (ha : a ≠ 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio a p * Real.rpow p (1 - a) = scaledCurvature a p := by
  have hp0 := ne_of_gt hp.1
  have hp1 := ne_of_gt (sub_pos.mpr hp.2)
  have hpa := ne_of_gt (Real.rpow_pos_of_pos hp.1 a)
  rw [curvatureRatio_formula ha0 ha hp]
  unfold scaledCurvature
  simp only [Real.rpow_eq_pow, Real.rpow_sub hp.1 a 1, Real.rpow_sub hp.1 a 2,
    Real.rpow_sub (sub_pos.mpr hp.2) a 1,
    Real.rpow_sub (sub_pos.mpr hp.2) a 2,
    Real.rpow_sub hp.1 1 a, Real.rpow_sub hp.1 2 a,
    Real.rpow_one, Real.rpow_two]
  field_simp [hp0, hp1, hpa, sub_ne_zero.mpr ha] <;> ring

lemma scaledCurvature_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    scaledCurvature a 0 = a := by
  have h2 : 2 - a ≠ 0 := by linarith [ha.2]
  simp [scaledCurvature, renyiSum, Real.zero_rpow (ne_of_gt ha.1), Real.zero_rpow h2]

lemma scaledCurvature_continuousAt_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (scaledCurvature a) 0 := by
  have hp : ContinuousAt (fun p : ℝ => Real.rpow p a) 0 :=
    Real.continuousAt_rpow_const 0 a (Or.inr ha.1.le)
  have hp2 : ContinuousAt (fun p : ℝ => Real.rpow p (2 - a)) 0 :=
    Real.continuousAt_rpow_const 0 (2 - a) (Or.inr (by linarith [ha.2]))
  have hq : ContinuousAt (fun p : ℝ => 1 - p) 0 :=
    continuousAt_const.sub continuousAt_id
  have hqp : ContinuousAt (fun p : ℝ => Real.rpow (1 - p) a) 0 :=
    hq.rpow continuousAt_const (Or.inl (by norm_num))
  have hS : ContinuousAt (renyiSum a) 0 := hp.add hqp
  have hS0 : renyiSum a 0 ≠ 0 := by
    simp [renyiSum, Real.zero_rpow (ne_of_gt ha.1)]
  have hpower : ContinuousAt
      (fun p : ℝ => Real.rpow (renyiSum a p) (renyiExponent a - 2)) 0 :=
    hS.rpow continuousAt_const (Or.inl hS0)
  have hd : (1 - (0 : ℝ)) ≠ 0 := by norm_num
  have hleft : ContinuousAt
      (fun p : ℝ => renyiSum a p *
        (1 + Real.rpow p (2 - a) * Real.rpow (1 - p) a / (1 - p) ^ 2)) 0 :=
    hS.mul (continuousAt_const.add ((hp2.mul hqp).div (hq.pow 2) (pow_ne_zero 2 hd)))
  have hright : ContinuousAt
      (fun p : ℝ => a * (renyiExponent a - 1) / (a - 1) *
        (Real.rpow p a - 2 * p * Real.rpow (1 - p) a / (1 - p) +
          Real.rpow p (2 - a) * (Real.rpow (1 - p) a) ^ 2 / (1 - p) ^ 2)) 0 :=
    continuousAt_const.mul
      ((hp.sub (((continuousAt_const.mul continuousAt_id).mul hqp).div hq hd)).add
        ((hp2.mul (hqp.pow 2)).div (hq.pow 2) (pow_ne_zero 2 hd)))
  exact ((continuousAt_const.mul hq).mul hpower).mul (hleft.add hright)

/-- The precise boundary asymptotic: rho_a(p) p^(1-a) tends to a for 0<a<1. -/
theorem curvatureRatio_scaled_tendsto {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℝ => curvatureRatio a p * Real.rpow p (1 - a))
      (𝓝[>] 0) (𝓝 a) := by
  have h := (scaledCurvature_continuousAt_zero ha).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rw [scaledCurvature_zero ha] at h
  apply Tendsto.congr' ?_ h
  have hlt : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlt] with p hp0 hp1
  exact (curvatureRatio_scaled ha.1 (ne_of_lt ha.2) ⟨hp0, hp1⟩).symm

/-- The lower half cannot satisfy a uniform curvature-ratio bound. This
formulation avoids using the real sSup of a set that is in fact unbounded. -/
theorem curvatureRatio_unbounded {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, M < curvatureRatio a p := by
  have hevent : ∀ᶠ p : ℝ in 𝓝[>] 0,
      a / 2 < curvatureRatio a p * Real.rpow p (1 - a) :=
    (curvatureRatio_scaled_tendsto ha).eventually_const_lt (by linarith [ha.1] : a / 2 < a)
  have hpPow : Tendsto (fun p : ℝ => Real.rpow p (1 - a))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 - a)
      (Or.inr (by linarith [ha.2]))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Real.rpow_eq_pow, Real.zero_rpow (by linarith [ha.2] : 1 - a ≠ 0)] using h
  have hM : 0 < max M 1 := lt_of_lt_of_le (by norm_num) (le_max_right M 1)
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0,
      Real.rpow p (1 - a) < a / (2 * max M 1) :=
    hpPow.eventually_lt_const (div_pos ha.1 (mul_pos (by norm_num) hM))
  have hlt : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨p, hp0, hp1, hlarge, hpow⟩ :=
    (eventually_mem_nhdsWithin.and (hlt.and (hevent.and hsmall))).exists
  have hpPos : 0 < Real.rpow p (1 - a) := Real.rpow_pos_of_pos hp0 _
  refine ⟨p, ⟨hp0, hp1⟩, ?_⟩
  have hbound : max M 1 * Real.rpow p (1 - a) < a / 2 := by
    have hmul := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hM)).mp hpow
    nlinarith
  have hratio : max M 1 < curvatureRatio a p :=
    (mul_lt_mul_right hpPos).mp (hbound.trans hlarge)
  exact (le_max_left M 1).trans_lt hratio

/-- In particular the claimed unit bound fails at every sub-Shannon index. -/
theorem curvatureRatio_not_le_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (∀ p ∈ Set.Ioo (0 : ℝ) 1, curvatureRatio a p ≤ 1) := by
  intro h
  obtain ⟨p, hp, hgt⟩ := curvatureRatio_unbounded ha 1
  exact (not_le_of_gt hgt) (h p hp)

end
end BinaryPair
