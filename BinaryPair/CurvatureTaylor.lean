import BinaryPair.Curvature

/-!
# Centered Taylor limits for the actual Φ family

The explicit real-power formula is smooth on the open probability interval.
Taylor–Peano at the center then identifies the ratio Φα/Φ₁ with the ratio of
the actual centered curvatures. This avoids differentiating an inverse at its
zero-derivative endpoint.
-/
namespace BinaryPair
noncomputable section
open Filter
open scoped Topology

/-- Every fixed-index member is smooth at interior probabilities. -/
theorem contDiffOn_phi (a : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (phi a) (Set.Ioo (0 : ℝ) 1) := by
  by_cases ha : a = 1
  · simpa only [ha] using contDiffOn_phi_one n
  rw [phi_of_ne_one a ha]
  have hx : ContDiffOn ℝ n (fun p : ℝ => p) (Set.Ioo (0 : ℝ) 1) := contDiffOn_id
  have hy := (contDiffOn_const :
    ContDiffOn ℝ n (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1)).sub hx
  have hxpow := hx.rpow_const_of_ne (p := a) (fun p hp => ne_of_gt hp.1)
  have hypow := hy.rpow_const_of_ne (p := a)
    (fun p hp => ne_of_gt (sub_pos.mpr hp.2))
  have hS : ContDiffOn ℝ n (renyiSum a) (Set.Ioo (0 : ℝ) 1) := hxpow.add hypow
  have hpow := hS.rpow_const_of_ne (p := renyiExponent a)
    (fun p hp => ne_of_gt (renyiSum_pos a hp))
  exact contDiffOn_const.add
    (contDiffOn_const.mul (hpow.sub contDiffOn_const))

private lemma iteratedDerivWithin_eq_of_isOpen (f : ℝ → ℝ) (n : ℕ)
    {S : Set ℝ} (hS : IsOpen S) {s : ℝ} (hs : s ∈ S) :
    iteratedDerivWithin n f S s = iteratedDeriv n f s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (hS.mem_nhds hs),
      iteratedDeriv_succ]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hS.mem_nhds hs] with p hp
    exact ih hp

/-- The actual second-order Peano expansion, with its linear term retained
at an arbitrary interior base point. -/
theorem phi_quadraticResidual_isLittleO (a : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Asymptotics.IsLittleO (𝓝 s)
      (fun p => phi a p - phi a s - deriv (phi a) s * (p - s) -
        deriv (deriv (phi a)) s / 2 * (p - s) ^ 2)
      (fun p => (p - s) ^ 2) := by
  have ht := taylor_isLittleO (convex_Ioo (0 : ℝ) 1) hs (contDiffOn_phi a 2)
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hs.1 hs.2)] at ht
  have hD (n : ℕ) : iteratedDerivWithin n (phi a) (Set.Ioo (0 : ℝ) 1) s =
      iteratedDeriv n (phi a) s := iteratedDerivWithin_eq_of_isOpen _ n isOpen_Ioo hs
  have he : (fun p => phi a p - taylorWithinEval (phi a) 2 (Set.Ioo (0 : ℝ) 1) s p) =
      (fun p => phi a p - phi a s - deriv (phi a) s * (p - s) -
        deriv (deriv (phi a)) s / 2 * (p - s) ^ 2) := by
    ext p
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, hD,
      iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul]
    norm_num [Nat.factorial] <;> ring
  rw [he] at ht
  exact ht

/-- Symmetry is visible directly in the explicit first derivatives. -/
theorem deriv_phi_half (a : ℝ) : deriv (phi a) (1 / 2) = 0 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  by_cases ha : a = 1
  · rw [ha, deriv_phi_one hp]
    norm_num [shannonFirst]
  · rw [deriv_phi ha hp]
    simp only [renyiFirst, renyiSumFirst_half, mul_zero]

/-- Center normalization and the vanishing first derivative leave precisely
the quadratic curvature term, with an o((p−1/2)²) error. -/
theorem phi_centerResidual_isLittleO {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsLittleO (𝓝 (1 / 2 : ℝ))
      (fun p => phi a p - kappa a / 2 * (p - 1 / 2) ^ 2)
      (fun p => (p - 1 / 2) ^ 2) := by
  have h := phi_quadraticResidual_isLittleO a
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  simpa only [ChenNair.phi_half ha, deriv_phi_half, zero_mul, sub_zero, kappa] using h

/-- The second-order coefficient is one half the centered curvature. -/
theorem phi_div_center_square_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p => phi a p / (p - 1 / 2) ^ 2)
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (kappa a / 2)) := by
  have hr := (phi_centerResidual_isLittleO ha).tendsto_div_nhds_zero
  have hsum : Tendsto (fun p : ℝ =>
      (phi a p - kappa a / 2 * (p - 1 / 2) ^ 2) / (p - 1 / 2) ^ 2 + kappa a / 2)
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (0 + kappa a / 2)) :=
    (hr.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have heq : (fun p : ℝ =>
      (phi a p - kappa a / 2 * (p - 1 / 2) ^ 2) / (p - 1 / 2) ^ 2 + kappa a / 2)
      =ᶠ[𝓝[≠] (1 / 2 : ℝ)] (fun p => phi a p / (p - 1 / 2) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hne : p - 1 / 2 ≠ 0 := sub_ne_zero.mpr (by simpa using hp)
    field_simp [hne] <;> ring
  exact Tendsto.congr' heq (by simpa only [zero_add] using hsum)

/-- The center ratio limit for the concrete functions, valid at every
positive index. No derivative or limit of `phiInv` is assumed. -/
theorem phi_ratio_tendsto_center {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p => phi a p / phi 1 p)
      (𝓝[≠] (1 / 2 : ℝ)) (𝓝 (kappa a / kappa 1)) := by
  have hk : kappa 1 ≠ 0 := ne_of_gt (kappa_pos (by norm_num : (0 : ℝ) < 1))
  have h := (phi_div_center_square_tendsto ha).div
    (phi_div_center_square_tendsto (by norm_num : (0 : ℝ) < 1))
    (div_ne_zero hk (by norm_num))
  have heq : (fun p : ℝ =>
      (phi a p / (p - 1 / 2) ^ 2) / (phi 1 p / (p - 1 / 2) ^ 2))
      =ᶠ[𝓝[≠] (1 / 2 : ℝ)] (fun p => phi a p / phi 1 p) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hne : p - 1 / 2 ≠ 0 := sub_ne_zero.mpr (by simpa using hp)
    by_cases hphi : phi 1 p = 0
    · simp [hphi]
    · field_simp [hne, hphi] <;> ring
  have hconst : (kappa a / 2) / (kappa 1 / 2) = kappa a / kappa 1 := by
    field_simp [hk] <;> ring
  rw [hconst] at h
  exact Tendsto.congr' heq h

end
end BinaryPair
