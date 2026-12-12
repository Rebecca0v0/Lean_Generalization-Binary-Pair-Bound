import BinaryPair.HellingerEndpoint
import BinaryPair.EntropyHellinger
import BinaryPair.EndpointIdentity
import BinaryPair.EndpointKL
import BinaryPair.Inverse
import BinaryPair.Hellinger

/-!
# An admissible inner index for every section

The two endpoint inputs of the KL supremum suffice to bound Hellinger
entropy. For each output, normalize the two likelihoods x,y by their sum.
The resulting entropy term controls their Hellinger distance. A logarithmic
remainder accounts for the bias of the reference input. The two linear
terms in the likelihood difference cancel upon summation.
-/

namespace BinaryPair

private noncomputable def endpointWeight (s : ℝ) : ℝ :=
  -Real.sqrt (s * (1 - s)) * Real.log (s * (1 - s))

private lemma normalized_endpoint_lower {s p : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hp : p ∈ Set.Icc 0 1) :
    let r := (1 - 2 * s) * (2 * p - 1)
    endpointWeight s * (1 - 2 * Real.sqrt (p * (1 - p))) ≤
      Real.log 2 * (1 - binaryEntropy p) + (r - Real.log (1 + r)) := by
  dsimp only
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 ≤ 1 - Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hr : (1 - 2 * s) * (2 * p - 1) ∈ Set.Ioc (-1) 1 := by
    have h₁ : |1 - 2 * s| < 1 := abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h₂ : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have ht : |(1 - 2 * s) * (2 * p - 1)| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h₂) h₁
    exact ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2.le⟩
  have hsq := Real.sq_sqrt (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  have hrt := Real.sqrt_nonneg (p * (1 - p))
  have hhi : 2 * Real.sqrt (p * (1 - p)) ≤ 1 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hb : 1 - 2 * Real.sqrt (p * (1 - p)) ≤ (2 * p - 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hhi hrt]
  apply le_trans (mul_le_mul_of_nonneg_right (hellinger_constant_upper hs) (sub_nonneg.mpr hhi))
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (binaryEntropy_le_hellinger hp) 1) hl.le) ?_
  apply le_trans _ (log_remainder_lower hr)
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg hk (sq_nonneg _))

/-- Per-output comparison, including a null output or a zero likelihood. -/
private lemma endpoint_output_lower {s x y : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let q := (1 - s) * x + s * y
    endpointWeight s * (x + y - 2 * Real.sqrt (x * y)) ≤
      x * Real.log (x / q) + y * Real.log (y / q) + (1 - 2 * s) * (x - y) := by
  rcases (add_nonneg hx hy).eq_or_lt with he | ht
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  dsimp only
  let p := x / (x + y)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx ht.le, (div_le_one ht).mpr (by linarith)⟩
  have hpx : (x + y) * p = x := mul_div_cancel₀ x ht.ne'
  have hpy : (x + y) * (1 - p) = y := by rw [mul_sub, mul_one, hpx]; ring
  have hsqrt : (x + y) * Real.sqrt (p * (1 - p)) = Real.sqrt (x * y) := by
    have he : x * y = (x + y) ^ 2 * (p * (1 - p)) := by
      linear_combination -y * hpx - ((x + y) * p) * hpy
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
  rw [endpointKL_identity hs hx hy ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left (normalized_endpoint_lower hs hp) ht.le)
  rw [← hsqrt]
  exact le_of_eq (by ring)

/-- The sum of the two endpoint output divergences is at least the
Hellinger entropy times the sum of the input divergences. -/
theorem hellinger_le_endpointKL (B : Pair) (hs : B.s ∈ Set.Ioo 0 1) :
    -Real.log (B.s * (1 - B.s)) * B.entropy hellinger ≤
      bernoulliKL B.c B.q + bernoulliKL (1 - B.d) B.q := by
  have hq := endpoint_output_lower hs B.hc.1 (sub_nonneg.mpr B.hd.2)
  have hr := endpoint_output_lower hs (sub_nonneg.mpr B.hc.2) B.hd.1
  dsimp only [endpointWeight] at hq hr
  rw [← B.q_eq] at hq
  rw [← B.one_sub_q_eq, mul_comm (1 - B.c) B.d] at hr
  rw [B.hellinger_identity, hellingerProfile, B.sqrt_one_sub_eta,
    Pair.bhattacharyya, bernoulliKL, bernoulliKL, sub_sub_cancel]
  linear_combination hq + hr

/-- A KL bound at the Hellinger endpoint, valid for every binary pair. -/
theorem hellinger_le_sstar (B : Pair) : B.entropy hellinger ≤ B.sstar := by
  by_cases h : B.s = 0 ∨ B.s = 1
  · rw [B.entropy_independent (show B.independent from h.imp_right Or.inl)]
    exact (sstar_mem_formula B).1
  have hs : B.s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne B.hs.1 (Ne.symm (not_or.mp h).1), lt_of_le_of_ne B.hs.2 (not_or.mp h).2⟩
  have hw : 0 < -Real.log (B.s * (1 - B.s)) := by
    apply neg_pos.mpr
    exact Real.log_neg (mul_pos hs.1 (sub_pos.mpr hs.2)) (by nlinarith [sq_nonneg B.s])
  exact le_of_mul_le_mul_left
    ((hellinger_le_endpointKL B hs).trans (endpointKL_le_sstar B hs)) hw

/-- The bottom corner of the admissible region, proved without paper axioms. -/
theorem admissible_half_half : Admissible (1 / 2) (1 / 2) := by
  intro B
  rw [ChenNair.right_inverse (by norm_num : (0 : ℝ) < 1 / 2) (sstar_mem_formula B)]
  have h : B.entropy (phi (1 / 2)) = B.entropy hellinger :=
    B.entropy_congr (fun _ hp => phi_hellinger_formula hp)
  rw [h]
  exact hellinger_le_sstar B

end BinaryPair
