import BinaryPair.CurvatureUpper

/-!
# The unique curvature maximizer above the Shannon index

Analyticity prevents the Shannon-to-alpha transport from agreeing with its
centered tangent on an interval. Its secant ratio is therefore strictly below
the centered curvature ratio at every positive input. A local convexity
comparison transfers this strict gap to the second derivatives away from the
balanced input. No strictness is imported from the reference paper.
-/
namespace BinaryPair
noncomputable section
open Filter Metric
open scoped Topology

private theorem analyticAt_rpow_const_of_pos {f : ℝ → ℝ} {p : ℝ}
    (hf : AnalyticAt ℝ f p) (hp : 0 < f p) (a : ℝ) :
    AnalyticAt ℝ (fun x => Real.rpow (f x) a) p := by
  have he := ((hf.log hp).mul (analyticAt_const (v := a))).rexp
  apply he.congr
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hp)] with x hx
  rw [Real.rpow_def_of_pos hx]

/-- Spatial analyticity follows directly from the displayed family formula,
including the separately defined Shannon member. -/
theorem phi_analyticAt_spatial (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (phi a) p := by
  by_cases ha : a = 1
  · subst a
    have hleft : AnalyticAt ℝ (fun x : ℝ => x * Real.log x) p :=
      analyticAt_id.mul (analyticAt_log hp.1)
    have hreflect : AnalyticAt ℝ (fun x : ℝ => 1 - x) p :=
      analyticAt_const.sub analyticAt_id
    have hright := hreflect.mul (hreflect.log (sub_pos.mpr hp.2))
    have hent := (hleft.add hright).neg.fun_div analyticAt_const
      (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    simpa [phi, binaryEntropy] using (analyticAt_const (v := (1 : ℝ))).sub hent
  · have hleft := analyticAt_rpow_const_of_pos (f := fun x : ℝ => x)
      analyticAt_id hp.1 a
    have hright := analyticAt_rpow_const_of_pos
      (analyticAt_const.sub analyticAt_id) (sub_pos.mpr hp.2) a
    have hsum : AnalyticAt ℝ (renyiSum a) p := hleft.add hright
    have hpower := analyticAt_rpow_const_of_pos hsum (renyiSum_pos a hp)
      (renyiExponent a)
    rw [phi_of_ne_one a ha]
    exact analyticAt_const.add (analyticAt_const.mul (hpower.sub analyticAt_const))

/-- The endpoint continuity needed below is proved from `x log x` and positive
real powers, not added to the trusted interface. -/
theorem phi_continuous_spatial {a : ℝ} (ha0 : 0 < a) : Continuous (phi a) := by
  by_cases ha : a = 1
  · subst a
    have hleft := Real.continuous_mul_log
    have hright : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have hent := (hleft.add hright).neg.div_const (Real.log 2)
    simpa [phi, binaryEntropy] using
      (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub hent
  · have hpow := Real.continuous_rpow_const ha0.le
    have hsum : Continuous (renyiSum a) :=
      hpow.add (hpow.comp (continuous_const.sub continuous_id))
    have houter := (Real.continuous_rpow_const (renyiExponent_pos ha0 ha).le).comp hsum
    rw [phi_of_ne_one a ha]
    exact continuous_const.add (continuous_const.mul (houter.sub continuous_const))

/-- The centered tangent is steeper than the endpoint chord when alpha>1. -/
theorem kappa_ratio_gt_one {a : ℝ} (ha : 1 < a) : 1 < kappa a / kappa 1 := by
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr ha0)
    (show a⁻¹ ≠ 1 by
      intro h
      have : a = 1 := inv_eq_one.mp h
      linarith)
  rw [Real.log_inv] at hlog
  have hnum : a - 1 < a * Real.log a := by
    have hscaled := mul_lt_mul_of_pos_left hlog ha0
    nlinarith [mul_inv_cancel₀ (ne_of_gt ha0)]
  have hformula : kappa a / kappa 1 = a * Real.log a / (a - 1) := by
    rw [kappa_of_ne_one ha0 (ne_of_gt ha), kappa_one]
    unfold renyiExponent
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
      sub_ne_zero.mpr (ne_of_gt ha)]
    <;> ring
  rw [hformula]
  apply (lt_div_iff₀ (sub_pos.mpr ha)).mpr
  simpa only [one_mul] using hnum

private theorem phi_no_proportional_near_half {a K : ℝ} (ha : 0 < a) (hK : K ≠ 1)
    (he : (fun p : ℝ => phi a p - K * phi 1 p)
      =ᶠ[𝓝 (1 / 2 : ℝ)] (0 : ℝ → ℝ)) : False := by
  let G : ℝ → ℝ := fun p => phi a p - K * phi 1 p
  have han : AnalyticOnNhd ℝ G (Set.Ioo 0 1) := by
    intro p hp
    exact (phi_analyticAt_spatial a hp).sub
      (analyticAt_const.mul (phi_analyticAt_spatial 1 hp))
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioo (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) he
  have hcont : Continuous G := (phi_continuous_spatial ha).sub
    (continuous_const.mul (phi_continuous_spatial (by norm_num : (0 : ℝ) < 1)))
  have he0 : G =ᶠ[𝓝[>] (0 : ℝ)] (0 : ℝ → ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with p hp0 hp1
    exact hall ⟨hp0, hp1⟩
  have hlim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' he0.symm
  have hz : G 0 = 0 := tendsto_nhds_unique
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  dsimp only [G] at hz
  rw [ChenNair.phi_zero ha, ChenNair.phi_zero (by norm_num : (0 : ℝ) < 1),
    mul_one] at hz
  exact hK (by linarith)

/-- Every positive transport input lies strictly below the centered tangent.
Equality would force a proportional spatial family on a neighborhood, hence
everywhere inside `(0,1)`, contradicting the common endpoint normalization. -/
theorem transport_lt_center_mul {a z : ℝ}
    (ha : a ∈ Set.Ioc (1 : ℝ) 2) (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    transport 1 a z < (kappa a / kappa 1) * z := by
  have ha0 : 0 < a := lt_trans (by norm_num) ha.1
  have ha' : a ∈ Set.Icc (1 : ℝ) 2 := ⟨ha.1.le, ha.2⟩
  have hz' : UnitInterval z := ⟨hz.1.le, hz.2⟩
  have hF := ChenNair.upper_transfer (a := 1) (by norm_num) ha.1.le ha.2
  rcases lt_or_eq_of_le (transport_le_center_mul ha' hz') with hlt | heq
  · exact hlt
  · have hlinear : ∀ t ∈ Set.Icc (0 : ℝ) z,
        transport 1 a t = (kappa a / kappa 1) * t := by
      intro t ht
      have hlow := hF.chord_from_zero ht.1 hz' ht.2 hz.1
      rw [heq] at hlow
      have hid : t / z * ((kappa a / kappa 1) * z) =
          (kappa a / kappa 1) * t := by
        field_simp [ne_of_gt hz.1] <;> ring
      rw [hid] at hlow
      exact le_antisymm (transport_le_center_mul ha' ⟨ht.1, ht.2.trans hz.2⟩) hlow
    apply False.elim
    apply phi_no_proportional_near_half ha0 (ne_of_gt (kappa_ratio_gt_one ha.1))
    have hsmall : ∀ᶠ p : ℝ in 𝓝 (1 / 2 : ℝ), phi 1 p < z := by
      apply (phi_continuous_spatial (by norm_num : (0 : ℝ) < 1)).continuousAt.eventually
      apply Iio_mem_nhds
      rw [ChenNair.phi_half (by norm_num : (0 : ℝ) < 1)]
      exact hz.1
    filter_upwards [hsmall,
      Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with p hsmall hp
    have hpmem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
    have hphi := ChenNair.phi_mem (by norm_num : (0 : ℝ) < 1) hpmem
    have hlin := hlinear (phi 1 p) ⟨hphi.1, hsmall.le⟩
    rw [transport_phi (by norm_num : (0 : ℝ) < 1) ha0 hpmem] at hlin
    change phi a p - (kappa a / kappa 1) * phi 1 p = 0
    exact sub_eq_zero.mpr hlin

theorem transport_ratio_lt_center {a z : ℝ}
    (ha : a ∈ Set.Ioc (1 : ℝ) 2) (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    transport 1 a z / z < kappa a / kappa 1 := by
  exact (div_lt_iff₀ hz.1).mpr (transport_lt_center_mul ha hz)

/-- Every noncentral probability has strictly positive Phi entropy. -/
theorem phi_pos_of_ne_half {a p : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hpne : p ≠ 1 / 2) : 0 < phi a p := by
  by_cases hp2 : p ≤ 1 / 2
  · have h := ChenNair.phi_strictAnti ha ⟨hp.1.le, hp2⟩
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
      (lt_of_le_of_ne hp2 hpne)
    simpa only [ChenNair.phi_half ha] using h
  · have h := ChenNair.phi_strictAnti ha
      (show 1 - p ∈ Set.Icc (0 : ℝ) (1 / 2) by constructor <;> linarith [hp.2])
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
      (show 1 - p < 1 / 2 by linarith)
    simpa only [ChenNair.phi_half ha,
      ChenNair.phi_symm ha ⟨hp.1.le, hp.2.le⟩] using h

/-- A positive chord endpoint below the local Shannon value gives a local
second-derivative bound, with its actual chord ratio as constant. -/
theorem deriv2_phi_le_transport_ratio {a p z : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hz : 0 < z) (hzp : z < phi 1 p) :
    deriv (deriv (phi a)) p ≤
      (transport 1 a z / z) * deriv (deriv (phi 1)) p := by
  have he : ∀ᶠ x : ℝ in 𝓝 p, x ∈ Set.Ioo (0 : ℝ) 1 ∧ z < phi 1 x :=
    (Ioo_mem_nhds hp.1 hp.2).and
      ((hasDerivAt_phi_one hp).continuousAt.eventually (Ioi_mem_nhds hzp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  apply curvature_le_of_transport_increment (D := Metric.ball p ε) (z := z) ha hz.le
    (convex_ball p ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    (fun x hx => (hball x hx).1) (fun x hx => (hball x hx).2.le)
  intro x y hx hy hxy
  exact (ChenNair.upper_transfer (a := 1) (by norm_num) ha.1 ha.2).increment_le_ratio
    ⟨hz.le.trans hx.1, hx.2⟩ ⟨hz.le.trans hy.1, hy.2⟩ hxy hz hy.1

/-- Away from the balanced input the upper-range curvature inequality is
strict, for every alpha strictly larger than one. -/
theorem curvatureRatio_lt_one {a p : ℝ}
    (ha : a ∈ Set.Ioc (1 : ℝ) 2) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hpne : p ≠ 1 / 2) : curvatureRatio a p < 1 := by
  have ha0 : 0 < a := lt_trans (by norm_num) ha.1
  have hphi := phi_pos_of_ne_half (by norm_num : (0 : ℝ) < 1) hp hpne
  let z := phi 1 p / 2
  have hz : 0 < z := div_pos hphi (by norm_num)
  have hzp : z < phi 1 p := by dsimp [z]; linarith
  have hzmem : z ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨hz, ?_⟩
    have hu := (ChenNair.phi_mem (by norm_num : (0 : ℝ) < 1) ⟨hp.1.le, hp.2.le⟩).2
    dsimp [z]
    linarith
  have hK := transport_ratio_lt_center ha hzmem
  have hbound := deriv2_phi_le_transport_ratio ⟨ha.1.le, ha.2⟩ hp hz hzp
  have hshannon : 0 < deriv (deriv (phi 1)) p := by
    rw [deriv2_phi_one hp]
    exact one_div_pos.mpr
      (mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (Real.log_pos (by norm_num)))
  have hstrict := hbound.trans_lt (mul_lt_mul_of_pos_right hK hshannon)
  have hscale : 0 < 4 * p * (1 - p) :=
    mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2)
  have hk1 := kappa_pos (by norm_num : (0 : ℝ) < 1)
  have hunit : 4 * p * (1 - p) * deriv (deriv (phi 1)) p = kappa 1 :=
    (div_eq_one_iff_eq (ne_of_gt hk1)).mp (curvatureRatio_one hp)
  have hright : 4 * p * (1 - p) *
      ((kappa a / kappa 1) * deriv (deriv (phi 1)) p) = kappa a := by
    calc
      _ = (kappa a / kappa 1) *
          (4 * p * (1 - p) * deriv (deriv (phi 1)) p) := by ring
      _ = kappa a := by rw [hunit, div_mul_cancel₀ _ (ne_of_gt hk1)]
  have h := mul_lt_mul_of_pos_left hstrict hscale
  rw [hright] at h
  exact (div_lt_one (kappa_pos ha0)).mpr h

/-- This is the strict uniqueness clause of Section V-C with its necessary
Shannon exception retained: the index range is `(1,2]`. -/
theorem curvatureRatio_eq_one_iff {a p : ℝ}
    (ha : a ∈ Set.Ioc (1 : ℝ) 2) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio a p = 1 ↔ p = 1 / 2 := by
  constructor
  · intro heq
    by_contra hpne
    have hlt := curvatureRatio_lt_one ha hp hpne
    rw [heq] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  · rintro rfl
    exact curvatureRatio_half (lt_trans (by norm_num) ha.1)

end
end BinaryPair
