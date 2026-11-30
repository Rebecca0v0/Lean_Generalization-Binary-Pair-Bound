import BinaryPair.Main

/-! Additional endpoint readings and equality statements from Proposition 1,
Corollary 1 and Remark 3. No additional trusted assumptions are introduced. -/

namespace BinaryPair

/-- The change from a posterior probability to its signed bias. -/
lemma sqrt_bias_identity (p : ℝ) :
    Real.sqrt (1 - (2 * p - 1) ^ 2) = 2 * Real.sqrt (p * (1 - p)) := by
  have h : 1 - (2 * p - 1) ^ 2 = 4 * (p * (1 - p)) := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Proposition 1, Hellinger reading (8), including deterministic posteriors. -/
theorem entropy_half_bias (B : Pair) :
    B.entropy (phi (1 / 2)) = Real.sqrt (1 - (2 * B.s - 1) ^ 2) -
      B.expect (fun p => Real.sqrt (1 - (2 * p - 1) ^ 2)) := by
  rw [entropy_half]
  unfold Pair.entropy Pair.expect hellinger
  simp only [sqrt_bias_identity]
  ring

/-- The distribution-dependent and channel-wide coefficients coincide at a DSBS. -/
lemma dsbs_eta (B : Pair) (h : B.dsbs) : B.eta = (1 - 2 * B.c) ^ 2 := by
  unfold Pair.eta
  rw [← h.2]
  have hleft : (1 - B.c) * (1 - B.c) = (1 - B.c) ^ 2 := by ring
  have hright : B.c * B.c = B.c ^ 2 := by ring
  rw [hleft, hright, Real.sqrt_sq (sub_nonneg.mpr B.hc.2),
    Real.sqrt_sq B.hc.1]
  ring

/-- Remark 3: every DSBS saturates the channel-wide family. The identity itself
holds for every positive index, beyond the interval of Theorem 2. -/
theorem theorem2_dsbs_equality (B : Pair) {a : ℝ} (ha : 0 < a)
    (h : B.dsbs) : B.entropy (phi a) = profile a B.eta := by
  calc
    B.entropy (phi a) = profile a B.sstar := dsbs_equality B ha h
    _ = profile a B.eta := by rw [Guo.dsbs_sstar B h, dsbs_eta B h]

/-- Corollary 1 in the explicit channel coordinates of equation (14). -/
theorem variance_bound_rational (B : Pair) :
    B.s ^ 2 * (1 - B.s) ^ 2 * B.k ^ 2 / (B.q * (1 - B.q)) ≤ B.sstar / 4 := by
  rw [← B.variance_rational]
  exact variance_bound B

/-- The equality cases in the rational form of Corollary 1. -/
theorem variance_rational_eq_iff (B : Pair) :
    B.s ^ 2 * (1 - B.s) ^ 2 * B.k ^ 2 / (B.q * (1 - B.q)) = B.sstar / 4 ↔
      B.independent ∨ B.dsbs := by
  rw [← B.variance_rational]
  exact variance_eq_iff B

end BinaryPair
