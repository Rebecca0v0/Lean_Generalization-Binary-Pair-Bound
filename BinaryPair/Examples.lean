import BinaryPair.Main
import BinaryPair.Counterexample

/-!
Lemma 3 and the concrete Z-channel counterexample of Proposition 2.
The contraction coefficient uses only the authorized Guo Z-channel theorem;
the remaining calculation is algebraic and uses the proved Hellinger identity.
-/

namespace BinaryPair
noncomputable section

/-- Lemma 3's entropy formula. It also covers endpoint channels, using the
model's convention for posteriors on zero-probability events. -/
theorem z_channel_entropy (B : Pair) {a : ℝ} (ha : 0 < a) (hd : B.d = 0) :
    B.entropy (phi a) =
      B.q * phi a (B.s / B.q) + (1 - B.q) - phi a B.s := by
  have hu : B.u = B.s / B.q := by simp [Pair.u, hd]
  have hv : B.v = 0 := by simp [Pair.v, hd]
  unfold Pair.entropy Pair.expect
  rw [hu, hv, ChenNair.phi_zero ha]
  ring

/-- The exact pair in Proposition 2: a balanced input and a Z-channel. -/
def counterexample : Pair where
  s := 1 / 2
  c := Real.sqrt 2 - 1
  d := 0
  hs := by norm_num
  hc := by
    constructor
    · linarith [sqrt_two_bounds.1]
    · linarith [sqrt_two_bounds.2]
  hd := by norm_num

theorem counterexample_q : counterexample.q = 1 / Real.sqrt (2 : ℝ) := by
  change (Real.sqrt (2 : ℝ) - 1) +
    (1 - (Real.sqrt (2 : ℝ) - 1) - 0) * (1 / 2) = 1 / Real.sqrt (2 : ℝ)
  simpa only [sub_zero] using counterexample_output_mass

/-- Proposition 2: the distribution-dependent contraction coefficient is `1/2`. -/
theorem counterexample_sstar : counterexample.sstar = 1 / 2 := by
  have hs : counterexample.s ∈ Set.Ioo (0 : ℝ) 1 := by
    norm_num [counterexample]
  have hc : counterexample.c ∈ Set.Ioo (0 : ℝ) 1 := by
    change 0 < Real.sqrt (2 : ℝ) - 1 ∧ Real.sqrt (2 : ℝ) - 1 < 1
    constructor
    · linarith [sqrt_two_bounds.1]
    · linarith [sqrt_two_bounds.2]
  rw [Guo.z_channel counterexample hs hc rfl, counterexample_q]
  exact counterexample_log_ratio

/-- Proposition 2: the exact Hellinger entropy, without decimal approximations. -/
theorem counterexample_entropy :
    counterexample.entropy (phi (1 / 2)) =
      1 - Real.sqrt (Real.sqrt (2 : ℝ) - 1) := by
  rw [entropy_half, counterexample.hellinger_balanced rfl]
  unfold hellingerProfile
  rw [counterexample.sqrt_one_sub_eta]
  simp [Pair.bhattacharyya, counterexample]

theorem counterexample_profile :
    profile (1 / 2) counterexample.sstar = 1 - 1 / Real.sqrt (2 : ℝ) := by
  rw [counterexample_sstar, profile_hellinger (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
  change 1 - Real.sqrt (1 - (1 / 2 : ℝ)) = 1 - 1 / Real.sqrt (2 : ℝ)
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]

/-- Proposition 2: the proposed bound at the Hellinger endpoint is false. -/
theorem counterexample_violation :
    profile (1 / 2) counterexample.sstar < counterexample.entropy (phi (1 / 2)) := by
  rw [counterexample_profile, counterexample_entropy]
  exact hellinger_counterexample_radicals

/-- In equation (24)'s notation, `S(1/2,2)` does not hold for all binary pairs. -/
theorem not_admissible_half_two : ¬ Admissible (1 / 2) 2 := by
  intro h
  have hb := h counterexample
  rw [phiInv_two (Guo.sstar_mem counterexample)] at hb
  exact (not_le_of_gt counterexample_violation) hb

end
end BinaryPair
