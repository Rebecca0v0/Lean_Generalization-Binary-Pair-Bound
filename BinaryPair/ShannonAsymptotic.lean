import BinaryPair.LocalAnalysis

/-!
# A nonzero cubic remainder for the actual Shannon entropy

This completes the weak-channel limit used to correct Section V-C. The
construction uses the concrete Φ₁, not a replacement polynomial. Taylor–Peano
remainders are composed with the two posterior paths and bounded by k³.
-/
namespace BinaryPair
noncomputable section
open Filter
open scoped Topology

/-- The output mass on the weak-channel path s=1/4, c₀=1/3. -/
def weakOutput (k : ℝ) : ℝ := 1 / 3 - k / 12

def weakFactorU (k : ℝ) : ℝ := (3 / 16) / weakOutput k

def weakFactorV (k : ℝ) : ℝ := -(3 / 16) / (1 - weakOutput k)

def weakPosteriorU (k : ℝ) : ℝ := 1 / 4 + k * weakFactorU k

def weakPosteriorV (k : ℝ) : ℝ := 1 / 4 + k * weakFactorV k

lemma weakOutput_continuous : Continuous weakOutput := by
  unfold weakOutput
  fun_prop

lemma weakFactorU_tendsto : Tendsto weakFactorU (𝓝 0) (𝓝 (9 / 16)) := by
  have h : Tendsto (fun k : ℝ => (3 / 16) / weakOutput k) (𝓝 0)
      (𝓝 ((3 / 16) / weakOutput 0)) :=
    tendsto_const_nhds.div (weakOutput_continuous.tendsto 0)
      (by norm_num [weakOutput] : weakOutput 0 ≠ 0)
  convert h using 1 <;> norm_num [weakFactorU, weakOutput]

lemma weakFactorV_tendsto : Tendsto weakFactorV (𝓝 0) (𝓝 (-9 / 32)) := by
  have h : Tendsto (fun k : ℝ => -(3 / 16) / (1 - weakOutput k)) (𝓝 0)
      (𝓝 (-(3 / 16) / (1 - weakOutput 0))) :=
    tendsto_const_nhds.div
      (tendsto_const_nhds.sub (weakOutput_continuous.tendsto 0))
      (by norm_num [weakOutput] : 1 - weakOutput 0 ≠ 0)
  convert h using 1 <;> norm_num [weakFactorV, weakOutput]

/-- Cubic little-o errors stay little-o(k³) along a displacement k*g(k),
provided g has a finite limit. This records the needed composition argument. -/
lemma littleO_cube_along_linear_displacement {r g : ℝ → ℝ} {s l : ℝ}
    (hr : Asymptotics.IsLittleO (𝓝 s) r (fun p => (p - s) ^ 3))
    (hg : Tendsto g (𝓝 0) (𝓝 l)) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun k => r (s + k * g k))
      (fun k => k ^ 3) := by
  have hin : Tendsto (fun k : ℝ => s + k * g k) (𝓝 0) (𝓝 s) := by
    have h0 : Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0) := tendsto_id
    have hs : Tendsto (fun _ : ℝ => s) (𝓝 0) (𝓝 s) := tendsto_const_nhds
    simpa only [zero_mul, add_zero] using hs.add (h0.mul hg)
  have hcomp := hr.comp_tendsto hin
  have hdisp : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun k => k * g k) (fun k => k) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun k : ℝ => k) (𝓝 0)).mul (hg.isBigO_one ℝ)
  have hcomp' : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun k => r (s + k * g k)) (fun k => (k * g k) ^ 3) := by
    simpa only [Function.comp_apply, add_sub_cancel_left] using hcomp
  exact hcomp'.trans_isBigO (hdisp.pow 3)

/-- The actual Shannon Taylor residual at the fixed input 1/4. -/
def weakShannonResidual (p : ℝ) : ℝ :=
  cubicResidual (phi 1) (1 / 4) (shannonFirst (1 / 4))
    (shannonSecond (1 / 4)) (shannonThird (1 / 4)) p

lemma weakShannonResidual_u_isLittleO :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun k => weakShannonResidual (weakPosteriorU k)) (fun k => k ^ 3) := by
  exact littleO_cube_along_linear_displacement
    (shannon_cubicResidual_isLittleO (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1))
    weakFactorU_tendsto

lemma weakShannonResidual_v_isLittleO :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun k => weakShannonResidual (weakPosteriorV k)) (fun k => k ^ 3) := by
  exact littleO_cube_along_linear_displacement
    (shannon_cubicResidual_isLittleO (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1))
    weakFactorV_tendsto

/-- The averaged Peano residual, after subtracting the cubic Taylor polynomial. -/
def weakShannonError (k : ℝ) : ℝ :=
  weakOutput k * weakShannonResidual (weakPosteriorU k) +
    (1 - weakOutput k) * weakShannonResidual (weakPosteriorV k)

lemma weakShannonError_isLittleO :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ)) weakShannonError (fun k => k ^ 3) := by
  have hu := (weakOutput_continuous.tendsto 0).isBigO_one ℝ
  have hvlim : Tendsto (fun k : ℝ => 1 - weakOutput k) (𝓝 0)
      (𝓝 (1 - weakOutput 0)) := tendsto_const_nhds.sub (weakOutput_continuous.tendsto 0)
  have hv := hvlim.isBigO_one ℝ
  have h1 := hu.mul_isLittleO weakShannonResidual_u_isLittleO
  have h2 := hv.mul_isLittleO weakShannonResidual_v_isLittleO
  simpa only [one_mul, weakShannonError] using h1.add h2

/-- The Shannon entropy residual after retaining only its quadratic term.
`weakShannonRemainder_eq_entropy` proves this scalar expression is exactly
that residual for the concrete admissible binary channels. -/
def weakShannonRemainder (k : ℝ) : ℝ :=
  shannonThird (1 / 4) / 6 * weakCubicCoefficient k * k ^ 3 + weakShannonError k

lemma weakCubicExample_u (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (weakCubicExample k hk).u = weakPosteriorU k := by
  have hq : (weakCubicExample k hk).q ≠ 0 := by
    rw [weakCubicExample_q]
    have : (0 : ℝ) < 1 / 3 - k / 12 := by linarith [hk.2]
    exact ne_of_gt this
  have h := (weakCubicExample k hk).weighted_center_u
  rw [weakCubicExample_q, weakCubicExample_k] at h
  change (1 / 3 - k / 12) * ((weakCubicExample k hk).u - (1 / 4)) =
    (1 / 4) * (1 - 1 / 4) * k at h
  rw [weakCubicExample_q] at hq
  have hu : (weakCubicExample k hk).u - (1 / 4) =
      (3 / 16) * k / (1 / 3 - k / 12) :=
    (eq_div_iff hq).mpr (by nlinarith [h])
  calc
    (weakCubicExample k hk).u = 1 / 4 + ((weakCubicExample k hk).u - 1 / 4) := by ring
    _ = 1 / 4 + (3 / 16) * k / (1 / 3 - k / 12) := by rw [hu]
    _ = weakPosteriorU k := by unfold weakPosteriorU weakFactorU weakOutput; ring

lemma weakCubicExample_v (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (weakCubicExample k hk).v = weakPosteriorV k := by
  have hq : 1 - (weakCubicExample k hk).q ≠ 0 := by
    rw [weakCubicExample_q]
    have : (0 : ℝ) < 1 - (1 / 3 - k / 12) := by linarith [hk.1]
    exact ne_of_gt this
  have h := (weakCubicExample k hk).weighted_center_v
  rw [weakCubicExample_q, weakCubicExample_k] at h
  change (1 - (1 / 3 - k / 12)) * ((weakCubicExample k hk).v - (1 / 4)) =
    -((1 / 4) * (1 - 1 / 4) * k) at h
  rw [weakCubicExample_q] at hq
  have hv : (weakCubicExample k hk).v - (1 / 4) =
      -(3 / 16) * k / (1 - (1 / 3 - k / 12)) :=
    (eq_div_iff hq).mpr (by nlinarith [h])
  calc
    (weakCubicExample k hk).v = 1 / 4 + ((weakCubicExample k hk).v - 1 / 4) := by ring
    _ = 1 / 4 + -(3 / 16) * k / (1 - (1 / 3 - k / 12)) := by rw [hv]
    _ = weakPosteriorV k := by unfold weakPosteriorV weakFactorV weakOutput; ring

lemma weakCubicExample_thirdMoment (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (weakCubicExample k hk).thirdMoment = weakCubicCoefficient k * k ^ 3 := by
  have h := weakCubicExample_residual k hk
  have hc := (weakCubicExample k hk).cubic_entropy
  change (weakCubicExample k hk).entropy (fun p => p ^ 3) =
    3 * (1 / 4 : ℝ) * (weakCubicExample k hk).variance +
      (weakCubicExample k hk).thirdMoment at hc
  linarith

/-- Exact agreement with the actual Φ₁ entropy minus its quadratic term. -/
theorem weakShannonRemainder_eq_entropy (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    weakShannonRemainder k = (weakCubicExample k hk).entropy (phi 1) -
      shannonSecond (1 / 4) / 2 * (weakCubicExample k hk).variance := by
  have h := (weakCubicExample k hk).entropy_cubic_decomposition (phi 1)
    (shannonFirst (1 / 4)) (shannonSecond (1 / 4)) (shannonThird (1 / 4))
  change (weakCubicExample k hk).entropy (phi 1) =
    shannonSecond (1 / 4) / 2 * (weakCubicExample k hk).variance +
    shannonThird (1 / 4) / 6 * (weakCubicExample k hk).thirdMoment +
      (weakCubicExample k hk).expect weakShannonResidual at h
  rw [weakCubicExample_thirdMoment] at h
  unfold Pair.expect at h
  rw [weakCubicExample_q, weakCubicExample_u, weakCubicExample_v] at h
  unfold weakShannonRemainder weakShannonError weakOutput
  linear_combination -h

private lemma shannon_limit_constant :
    shannonThird (1 / 4) / 6 * (729 / 16384) = -27 / (256 * Real.log 2) := by
  have h := shannon_cubic_coefficient
  rw [deriv3_phi_one (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1),
    weakCubicCoefficient_zero] at h
  exact h

/-- The exact, nonzero limit asserted in the manuscript audit. -/
theorem weakShannonRemainder_div_cube_tendsto :
    Tendsto (fun k : ℝ => weakShannonRemainder k / k ^ 3)
      (𝓝[≠] 0) (𝓝 (-27 / (256 * Real.log 2))) := by
  have hc : Tendsto (fun k : ℝ => shannonThird (1 / 4) / 6 * weakCubicCoefficient k)
      (𝓝 0) (𝓝 (-27 / (256 * Real.log 2))) := by
    have hconst : Tendsto (fun _ : ℝ => shannonThird (1 / 4) / 6) (𝓝 0)
        (𝓝 (shannonThird (1 / 4) / 6)) := tendsto_const_nhds
    simpa only [shannon_limit_constant] using hconst.mul weakCubicCoefficient_tendsto
  have he := weakShannonError_isLittleO.tendsto_div_nhds_zero
  have hs := (hc.mono_left nhdsWithin_le_nhds).add (he.mono_left nhdsWithin_le_nhds)
  have heq : (fun k : ℝ => shannonThird (1 / 4) / 6 * weakCubicCoefficient k +
      weakShannonError k / k ^ 3) =ᶠ[𝓝[≠] 0]
        (fun k => weakShannonRemainder k / k ^ 3) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk0 : k ≠ 0 := by simpa using hk
    unfold weakShannonRemainder
    field_simp [hk0] <;> ring
  exact Tendsto.congr' heq (by simpa only [add_zero] using hs)

/-- The cubic estimate holds for the actual Shannon residual. -/
theorem weakShannonRemainder_isBigO_cube :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) weakShannonRemainder (fun k => k ^ 3) := by
  have hc := (tendsto_const_nhds.mul weakCubicCoefficient_tendsto :
    Tendsto (fun k : ℝ => shannonThird (1 / 4) / 6 * weakCubicCoefficient k)
      (𝓝 0) (𝓝 (shannonThird (1 / 4) / 6 * (729 / 16384)))).isBigO_one ℝ
  have hprod := hc.mul (Asymptotics.isBigO_refl (fun k : ℝ => k ^ 3) (𝓝 0))
  have hcubic : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun k => shannonThird (1 / 4) / 6 * weakCubicCoefficient k * k ^ 3)
      (fun k => k ^ 3) := by simpa only [one_mul] using hprod
  exact hcubic.add_isLittleO weakShannonError_isLittleO

/-- Hence the manuscript's O(k⁴) claim is false even at the actual α=1
member, with nondegenerate channels approaching independence from k>0. -/
theorem weakShannonRemainder_not_isBigO_fourth_right :
    ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) weakShannonRemainder (fun k => k ^ 4) := by
  intro h
  have hp : Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun k : ℝ => k ^ 4)
      (fun k => k ^ 3) := Asymptotics.isLittleO_pow_pow (by norm_num : 3 < 4)
  have hz := (h.trans_isLittleO (hp.mono nhdsWithin_le_nhds)).tendsto_div_nhds_zero
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (by
    intro k hk
    simpa using (ne_of_gt hk : k ≠ 0))
  have he : (0 : ℝ) = -27 / (256 * Real.log 2) := tendsto_nhds_unique hz
    (weakShannonRemainder_div_cube_tendsto.mono_left hle)
  have hn : -27 / (256 * Real.log (2 : ℝ)) ≠ 0 :=
    div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (ne_of_gt (Real.log_pos (by norm_num))))
  exact hn he.symm

/-- Agreement with the quadratic expression printed in Section V-C, retaining
the exact output probability q(k). -/
theorem weakShannonRemainder_eq_rational (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    weakShannonRemainder k = (weakCubicExample k hk).entropy (phi 1) -
      deriv (deriv (phi 1)) (1 / 4) / 2 *
        ((1 / 4 : ℝ) ^ 2 * (1 - 1 / 4) ^ 2 * k ^ 2 /
          (weakOutput k * (1 - weakOutput k))) := by
  rw [weakShannonRemainder_eq_entropy, deriv2_phi_one
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1), Pair.variance_rational,
    weakCubicExample_k, weakCubicExample_q] <;> rfl

/-- A total function whose nonzero branch is literally the concrete pair's
Shannon entropy residual. The extension outside [0,1] does not affect the
right-sided limit at zero. -/
def weakShannonActualRemainder (k : ℝ) : ℝ :=
  if hk : k ∈ Set.Icc (0 : ℝ) 1 then
    (weakCubicExample k hk).entropy (phi 1) -
      shannonSecond (1 / 4) / 2 * (weakCubicExample k hk).variance
  else 0

lemma weakShannonActualRemainder_eventuallyEq :
    weakShannonActualRemainder =ᶠ[𝓝[>] (0 : ℝ)] weakShannonRemainder := by
  have h1 : ∀ᶠ k : ℝ in 𝓝[>] 0, k < 1 :=
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h1] with k hk0 hk1
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hk0, le_of_lt hk1⟩
  simp only [weakShannonActualRemainder, dif_pos hk]
  exact (weakShannonRemainder_eq_entropy k hk).symm

/-- The right-sided normalized limit for the literal binary-pair entropy. -/
theorem weakShannonActualRemainder_div_cube_tendsto :
    Tendsto (fun k : ℝ => weakShannonActualRemainder k / k ^ 3)
      (𝓝[>] 0) (𝓝 (-27 / (256 * Real.log 2))) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (by
    intro k hk
    simpa using (ne_of_gt hk : k ≠ 0))
  apply Tendsto.congr' ?_ (weakShannonRemainder_div_cube_tendsto.mono_left hle)
  filter_upwards [weakShannonActualRemainder_eventuallyEq] with k hk
  rw [hk]

/-- The corrected cubic order for the literal binary-pair entropy residual. -/
theorem weakShannonActualRemainder_isBigO_cube :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) weakShannonActualRemainder (fun k => k ^ 3) := by
  exact (weakShannonRemainder_isBigO_cube.mono nhdsWithin_le_nhds).congr'
    weakShannonActualRemainder_eventuallyEq.symm Filter.EventuallyEq.rfl

/-- Direct formal refutation of the general O(k⁴) claim at α=1. -/
theorem weakShannonActualRemainder_not_isBigO_fourth :
    ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) weakShannonActualRemainder (fun k => k ^ 4) := by
  intro h
  exact weakShannonRemainder_not_isBigO_fourth_right
    (h.congr' weakShannonActualRemainder_eventuallyEq Filter.EventuallyEq.rfl)

end
end BinaryPair
