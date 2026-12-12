import BinaryPair.Functions

/-! Decomposition of the endpoint KL expression into binary entropy and a logarithmic remainder. -/

namespace BinaryPair

/-- A zero weight annihilates its logarithm even at the boundary. -/
private lemma weighted_log_rescale (a : ℝ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    a * Real.log (a / q) =
      a * (Real.log (a / t) + Real.log 2 - Real.log (2 * q / t)) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Real.log_div ha hq.ne', Real.log_div ha ht.ne',
    Real.log_div (by positivity) ht.ne', Real.log_mul (by norm_num) hq.ne']
  ring

/-- Normalizing by the total mass separates the endpoint KL expression into
the entropy deficit in nats and the remainder `r - log (1 + r)`. Both
deterministic inputs are included. -/
theorem endpointKL_identity {s x y : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < x + y) :
    let p := x / (x + y)
    let q := (1 - s) * x + s * y
    let r := (1 - 2 * s) * (2 * p - 1)
    x * Real.log (x / q) + y * Real.log (y / q) + (1 - 2 * s) * (x - y) =
      (x + y) * (Real.log 2 * (1 - binaryEntropy p) + (r - Real.log (1 + r))) := by
  intro p q r
  have hq : 0 < q := by
    rcases hx.eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) hx)
        (mul_pos hs.1 (by linarith))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs.2) h) (mul_nonneg hs.1.le hy)
  have hxp : x = (x + y) * p := (mul_div_cancel₀ x ht.ne').symm
  have hyp : y = (x + y) * (1 - p) := by
    rw [mul_sub, mul_one, ← hxp]
    ring
  have hratio : y / (x + y) = 1 - p := by
    rw [div_eq_iff ht.ne', mul_comm (1 - p), ← hyp]
  have hlinear : (1 - 2 * s) * (x - y) = (x + y) * r := by
    dsimp [r]
    linear_combination 2 * (1 - 2 * s) * hxp
  have hr : 2 * q / (x + y) = 1 + r := by
    apply (div_eq_iff ht.ne').mpr
    dsimp [q]
    linear_combination hlinear
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [weighted_log_rescale x ht hq, weighted_log_rescale y ht hq, hratio, hr,
    binaryEntropy, mul_sub (Real.log 2), mul_one, mul_div_cancel₀ _ hlog]
  linear_combination Real.log p * hxp + Real.log (1 - p) * hyp + hlinear

end BinaryPair
