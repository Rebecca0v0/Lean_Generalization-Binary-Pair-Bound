import BinaryPair.KLBasic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform KL estimates for the asymmetric weak channel

The input estimate includes the two deterministic alternative laws. It retains
the quartic term, which is needed when optimizing the KL quotient. The output
estimate only needs to be sharp through degree three.
-/

namespace BinaryPair

/-- Compare a function with its value at zero along the segment from 0 to x.
The derivative has the sign of the argument, on either side of zero. -/
private lemma minimum_at_zero (f : ℝ → ℝ)
    (hf : ∀ y, -1 < y → ∃ b : ℝ, 0 ≤ b ∧ HasDerivAt f (y * b) y)
    {x : ℝ} (hx : -1 < x) : f 0 ≤ f x := by
  let g := fun t : ℝ => f (t * x)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t := by
    have htx : -1 < t * x := by
      by_cases h : 0 ≤ x
      · linarith [mul_nonneg ht.1 h]
      · nlinarith [mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge h)]
    obtain ⟨b, hb, hf'⟩ := hf (t * x) htx
    refine ⟨t * x * b * (1 * x), ?_, hf'.comp t ((hasDerivAt_id' t).mul_const x)⟩
    rw [show t * x * b * (1 * x) = t * b * x ^ 2 by ring]
    exact mul_nonneg (mul_nonneg ht.1 hb) (sq_nonneg _)
  have hm : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_, _, h⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, _, h⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hd', h⟩ := hd t (interior_subset ht)
      rwa [h.deriv]
  simpa only [g, zero_mul, one_mul] using
    hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

/-- The odd degree-five truncation of (1+x) log(1+x) is a global lower
bound. After dividing by 1+x, the derivative of the difference simplifies
to x⁵ / (5(1+x)²). -/
private lemma weighted_log_lower {x : ℝ} (hx : -1 ≤ x) :
    x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 12 - x ^ 5 / 20 ≤
      (1 + x) * Real.log (1 + x) := by
  rcases hx.eq_or_lt with he | hx
  · rw [← he]
    norm_num
  let P := fun y : ℝ => y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 12 - y ^ 5 / 20
  let f := fun y : ℝ => Real.log (1 + y) - P y / (1 + y)
  have hf (y : ℝ) (hy : -1 < y) : ∃ b : ℝ, 0 ≤ b ∧ HasDerivAt f (y * b) y := by
    have hn : 1 + y ≠ 0 := by linarith
    refine ⟨y ^ 4 / (5 * (1 + y) ^ 2), by positivity, ?_⟩
    have h := hasDerivAt_id' y
    have h₃ := (h.add ((h.pow 2).div_const 2)).sub ((h.pow 3).div_const 6)
    have hP := (h₃.add ((h.pow 4).div_const 12)).sub ((h.pow 5).div_const 20)
    have h₁ := h.const_add 1
    convert (h₁.log hn).sub (hP.div h₁ hn) using 1
    norm_num
    field_simp [hn]
    ring
  have h := minimum_at_zero f hf hx
  have h0 : f 0 = 0 := by norm_num [f, P]
  rw [h0] at h
  exact (div_le_iff₀' (show 0 < 1 + x by linarith)).mp (sub_nonneg.mp h)

/-- A global cubic upper bound for the logarithm gives a quartic upper
bound after multiplication by the nonnegative weight. -/
private lemma weighted_log_upper {x : ℝ} (hx : -1 < x) :
    (1 + x) * Real.log (1 + x) ≤ x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 3 := by
  let f := fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y)
  have hf (y : ℝ) (hy : -1 < y) : ∃ b : ℝ, 0 ≤ b ∧ HasDerivAt f (y * b) y := by
    have hp : 0 < 1 + y := by linarith
    refine ⟨y ^ 2 / (1 + y), by positivity, ?_⟩
    have h := hasDerivAt_id' y
    have hP := (h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)
    convert hP.sub ((h.const_add 1).log hp.ne') using 1
    norm_num
    field_simp [hp.ne']
    ring
  have h := minimum_at_zero f hf hx
  have h0 : f 0 = 0 := by norm_num [f]
  rw [h0] at h
  have hu : Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := sub_nonneg.mp h
  exact (mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1 + x)).trans_eq (by ring)

/-- Input divergence from the balanced law, including both endpoints. -/
theorem kl_input_lower {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    z ^ 2 / 2 + z ^ 4 / 12 ≤ bernoulliKL ((1 + z) / 2) (1 / 2) := by
  unfold bernoulliKL
  rw [show (1 + z) / 2 / (1 / 2) = 1 + z by ring,
    show (1 - (1 + z) / 2) / (1 - 1 / 2) = 1 + -z by ring]
  have hl := weighted_log_lower hz.1
  have hr := weighted_log_lower (show -1 ≤ -z by linarith [hz.2])
  linear_combination hl / 2 + hr / 2

/-- Output divergence from the fixed law of mass 3/4. -/
theorem kl_output_upper {w : ℝ} (hw : w ∈ Set.Icc (-(1 / 6)) (1 / 6)) :
    bernoulliKL (3 * (1 + w) / 4) (3 / 4) ≤ 3 * w ^ 2 / 2 + w ^ 3 + 12 * w ^ 4 := by
  unfold bernoulliKL
  rw [show 3 * (1 + w) / 4 / (3 / 4) = 1 + w by ring,
    show (1 - 3 * (1 + w) / 4) / (1 - 3 / 4) = 1 + -3 * w by ring]
  have hl := weighted_log_upper (show -1 < w by linarith [hw.1])
  have hr := weighted_log_upper (show -1 < -3 * w by linarith [hw.2])
  linear_combination 3 * hl / 4 + hr / 4 + 5 * sq_nonneg (w ^ 2)

end BinaryPair
