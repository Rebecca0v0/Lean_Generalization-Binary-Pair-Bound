import BinaryPair.Model
import Mathlib.Tactic.NormNum.RealSqrt

/-! The Hellinger identity (Lemma 4) is proved algebraically, with no
additional trusted result. In particular the argument includes null outputs. -/

namespace BinaryPair
noncomputable section

def hellinger (p : ℝ) : ℝ := 1 - 2 * Real.sqrt (p * (1 - p))

def hellingerProfile (t : ℝ) : ℝ := 1 - Real.sqrt (1 - t)

private lemma eq_of_nonneg_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 = y ^ 2) : x = y := by
  have := congrArg Real.sqrt h
  simpa only [Real.sqrt_sq hx, Real.sqrt_sq hy] using this

private lemma weighted_sqrt (w p : ℝ) (hw : 0 ≤ w)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    w * Real.sqrt (p * (1 - p)) = Real.sqrt ((w * p) * (w * (1 - p))) := by
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hprod : 0 ≤ (w * p) * (w * (1 - p)) :=
    mul_nonneg (mul_nonneg hw hp.1) (mul_nonneg hw (sub_nonneg.mpr hp.2))
  apply eq_of_nonneg_sq_eq (mul_nonneg hw (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt hpp, Real.sq_sqrt hprod]
  ring

namespace Pair

def bhattacharyya (B : Pair) : ℝ :=
  Real.sqrt (B.c * (1 - B.d)) + Real.sqrt (B.d * (1 - B.c))

lemma bhattacharyya_nonneg (B : Pair) : 0 ≤ B.bhattacharyya := by
  unfold bhattacharyya
  positivity

lemma eta_complement (B : Pair) : B.eta + B.bhattacharyya ^ 2 = 1 := by
  have ha : 0 ≤ B.c * (1 - B.d) := mul_nonneg B.hc.1 (sub_nonneg.mpr B.hd.2)
  have hb : 0 ≤ B.d * (1 - B.c) := mul_nonneg B.hd.1 (sub_nonneg.mpr B.hc.2)
  have hx : 0 ≤ (1 - B.c) * (1 - B.d) :=
    mul_nonneg (sub_nonneg.mpr B.hc.2) (sub_nonneg.mpr B.hd.2)
  have hy : 0 ≤ B.c * B.d := mul_nonneg B.hc.1 B.hd.1
  have hcross : Real.sqrt (B.c * (1 - B.d)) * Real.sqrt (B.d * (1 - B.c)) =
      Real.sqrt ((1 - B.c) * (1 - B.d)) * Real.sqrt (B.c * B.d) := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_mul hx]
    congr 1
    ring
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  unfold eta bhattacharyya
  nlinarith

lemma eta_mem (B : Pair) : B.eta ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sq_nonneg _
  · have := B.eta_complement
    nlinarith [sq_nonneg B.bhattacharyya]

lemma bhattacharyya_le_one (B : Pair) : B.bhattacharyya ≤ 1 := by
  have := B.eta_complement
  have := B.eta_mem.1
  have := B.bhattacharyya_nonneg
  nlinarith

lemma sqrt_one_sub_eta (B : Pair) : Real.sqrt (1 - B.eta) = B.bhattacharyya := by
  have h : 1 - B.eta = B.bhattacharyya ^ 2 := by linarith [B.eta_complement]
  rw [h, Real.sqrt_sq B.bhattacharyya_nonneg]

lemma weighted_sqrt_u (B : Pair) :
    B.q * Real.sqrt (B.u * (1 - B.u)) =
      Real.sqrt (B.s * (1 - B.s)) * Real.sqrt (B.c * (1 - B.d)) := by
  rw [weighted_sqrt B.q B.u B.q_mem.1 B.u_mem, B.weighted_u, B.weighted_one_sub_u]
  have h : (B.s * (1 - B.d)) * ((1 - B.s) * B.c) =
      (B.s * (1 - B.s)) * (B.c * (1 - B.d)) := by ring
  rw [h, Real.sqrt_mul (mul_nonneg B.hs.1 (sub_nonneg.mpr B.hs.2))]

lemma weighted_sqrt_v (B : Pair) :
    (1 - B.q) * Real.sqrt (B.v * (1 - B.v)) =
      Real.sqrt (B.s * (1 - B.s)) * Real.sqrt (B.d * (1 - B.c)) := by
  rw [weighted_sqrt (1 - B.q) B.v (sub_nonneg.mpr B.q_mem.2) B.v_mem,
    B.weighted_v, B.weighted_one_sub_v]
  have h : (B.s * B.d) * ((1 - B.s) * (1 - B.c)) =
      (B.s * (1 - B.s)) * (B.d * (1 - B.c)) := by ring
  rw [h, Real.sqrt_mul (mul_nonneg B.hs.1 (sub_nonneg.mpr B.hs.2))]

lemma hellinger_identity (B : Pair) :
    B.entropy hellinger = 2 * Real.sqrt (B.s * (1 - B.s)) *
      hellingerProfile B.eta := by
  have hu := B.weighted_sqrt_u
  have hv := B.weighted_sqrt_v
  unfold entropy expect hellinger hellingerProfile
  rw [B.sqrt_one_sub_eta]
  unfold bhattacharyya
  linear_combination -2 * hu - 2 * hv

lemma input_hellinger_factor_mem (B : Pair) :
    2 * Real.sqrt (B.s * (1 - B.s)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ B.s * (1 - B.s) := mul_nonneg B.hs.1 (sub_nonneg.mpr B.hs.2)
  have hsq := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (B.s * (1 - B.s))
  constructor
  · positivity
  · nlinarith [sq_nonneg (B.s - 1 / 2)]

lemma hellingerProfile_nonneg (B : Pair) : 0 ≤ hellingerProfile B.eta := by
  unfold hellingerProfile
  rw [B.sqrt_one_sub_eta]
  linarith [B.bhattacharyya_le_one]

/-- The base case for Theorem 2. -/
theorem hellinger_bound (B : Pair) : B.entropy hellinger ≤ hellingerProfile B.eta := by
  rw [B.hellinger_identity]
  exact mul_le_of_le_one_left B.hellingerProfile_nonneg B.input_hellinger_factor_mem.2

/-- Lemma 4 in the paper's `sqrt (1 - τ²)` notation. -/
theorem hellinger_identity_tau (B : Pair) :
    B.entropy hellinger = Real.sqrt (1 - (2 * B.s - 1) ^ 2) *
      hellingerProfile B.eta := by
  rw [B.hellinger_identity]
  have h : 1 - (2 * B.s - 1) ^ 2 = 4 * (B.s * (1 - B.s)) := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Equality at input probability one half, for every binary channel. -/
theorem hellinger_balanced (B : Pair) (hs : B.s = 1 / 2) :
    B.entropy hellinger = hellingerProfile B.eta := by
  rw [B.hellinger_identity_tau, hs]
  norm_num

/-- Any proposed channel-wide replacement must dominate η at each channel,
provided it is valid for the balanced input. This is Remark 3. -/
theorem eta_optimal_at_balanced (B : Pair) (hs : B.s = 1 / 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hbound : B.entropy hellinger ≤ hellingerProfile t) : B.eta ≤ t := by
  rw [B.hellinger_balanced hs] at hbound
  unfold hellingerProfile at hbound
  have hroot : Real.sqrt (1 - t) ≤ Real.sqrt (1 - B.eta) := by linarith
  have hsq := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  have hsq' := Real.sq_sqrt (sub_nonneg.mpr B.eta_mem.2)
  have hn := Real.sqrt_nonneg (1 - t)
  have hn' := Real.sqrt_nonneg (1 - B.eta)
  nlinarith

end Pair
end
end BinaryPair
