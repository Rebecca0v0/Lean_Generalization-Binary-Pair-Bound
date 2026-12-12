import BinaryPair.ConjectureChannel
import BinaryPair.ConjecturePhi
import BinaryPair.Quadratic

/-!
# Conjecture 1

The same asymmetric channel path works for every fixed index below one
in the proposed range. Its two signed posterior biases are -t and 3t.
Their weighted second and fourth powers are 3t² and 21t⁴. The upper bound
on the contraction coefficient has leading term 3t² and correction 2t⁴.
Consequently the fourth-order gap is positive exactly when 12T > 2,
where T is the ratio of the fourth and second coefficients at the center.

The comparison below uses explicit two-sided error bounds so that even the
profile evaluated at the unknown KL supremum can be estimated directly.
This module does not import the external results in BinaryPair.Trusted.
-/

namespace BinaryPair
namespace AsymmetricChannel
open Filter
open scoped Topology

/-- A two-sided Taylor estimate on one interval, reused at all three biases. -/
private lemma expansion_bounds {f : ℝ → ℝ} {A T ε : ℝ}
    (he : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun z => f z - A * z ^ 2 - A * T * z ^ 4) (fun z => z ^ 4))
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, |z| < r →
      A * z ^ 2 + (A * T - ε) * z ^ 4 ≤ f z ∧
      f z ≤ A * z ^ 2 + (A * T + ε) * z ^ 4 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (he.def hε)
  refine ⟨r, hr, fun z hz => ?_⟩
  have h : ‖f z - A * z ^ 2 - A * T * z ^ 4‖ ≤ ε * ‖z ^ 4‖ :=
    hball (show z ∈ Metric.ball (0 : ℝ) r by simpa [Real.dist_eq] using hz)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- Compare the two fourth-order polynomials before introducing the entropy.
Dividing the difference by t⁴ removes the common quadratic term. -/
private lemma polynomial_gap {A T ε : ℝ} (hgap : 30 * ε < A * (12 * T - 2)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      A * bound t + (A * T + ε) * (bound t) ^ 2 <
        3 * A * t ^ 2 + 21 * (A * T - ε) * t ^ 4 := by
  let g := fun t : ℝ => 2 * A / (1 - 48 * t ^ 2) +
    (A * T + ε) * (3 + 2 * t ^ 2 / (1 - 48 * t ^ 2)) ^ 2
  have hc : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := norm_num)
  have h0 : g 0 < 21 * (A * T - ε) := by
    norm_num [g]
    linarith
  have hg : ∀ᶠ t : ℝ in 𝓝 0, g t < 21 * (A * T - ε) :=
    hc.preimage_mem_nhds (Iio_mem_nhds h0)
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
  have ht0 : 0 < t := ht
  have hp := mul_lt_mul_of_pos_right h (by positivity : 0 < t ^ 4)
  unfold g at hp
  unfold bound
  linear_combination hp

/-- Every sufficiently small positive parameter yields a counterexample.
Only the choice of how small t must be depends on the Rényi index. -/
theorem eventually_violation {a : ℝ} (ha : a ∈ Set.Ico (1 / 2) 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ht : t ∈ Set.Ioo 0 (1 / 12),
      profile a (pair t ht).sstar < (pair t ht).entropy (phi a) := by
  obtain ⟨A, T, hA, hT, he⟩ := phi_fourth_expansion ha
  let ε := A * (12 * T - 2) / 60
  have hε : 0 < ε := div_pos (mul_pos hA (sub_pos.mpr hT)) (by norm_num)
  have hgap : 30 * ε < A * (12 * T - 2) := by unfold ε at hε ⊢; linarith
  obtain ⟨r, hr, h⟩ := expansion_bounds (f := fun z => phi a ((1 - z) / 2)) he hε
  have hhalf : phi a (1 / 2) = 0 := by
    have hh := h 0 (by simpa using hr)
    simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, add_zero] at hh
    exact le_antisymm hh.2 hh.1
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t < min (1 / 12) (r / 3) :=
    eventually_lt_nhds (lt_min (by norm_num) (by positivity))
  filter_upwards [polynomial_gap hgap, hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hcomp hsmall' ht0
  have ht : t ∈ Set.Ioo 0 (1 / 12) := ⟨ht0, (lt_min_iff.mp hsmall').1⟩
  have htr : t < r / 3 := (lt_min_iff.mp hsmall').2
  refine ⟨ht, ?_⟩
  have hlo : 3 * A * t ^ 2 + 21 * (A * T - ε) * t ^ 4 ≤
      (pair t ht).entropy (phi a) := by
    have hu := (h (-t) (by rw [abs_neg, abs_of_pos ht.1]; linarith)).1
    have hv := (h (3 * t) (by rw [abs_of_pos (by linarith [ht.1])]; linarith)).1
    rw [entropy ht, hhalf]
    linear_combination 3 * hu / 4 + hv / 4
  have hs := sstar_bounds ht
  have hsqrt : |Real.sqrt (pair t ht).sstar| < r := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hle := Real.sqrt_le_sqrt (hs.2.trans (bound_le ht))
    rw [Real.sqrt_sq (by linarith [ht.1] : 0 ≤ 2 * t)] at hle
    linarith
  have hhi := (h _ hsqrt).2
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hs.1] at hhi
  have hcoef : 0 ≤ A * T + ε := add_nonneg (mul_nonneg hA.le (by linarith)) hε.le
  exact lt_of_le_of_lt (hhi.trans (add_le_add (mul_le_mul_of_nonneg_left hs.2 hA.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) hcoef))) (hcomp.trans_le hlo)

end AsymmetricChannel

open AsymmetricChannel in
/-- Conjecture 1, including the Hellinger endpoint. The witness can be
chosen strictly inside the channel parameter square. -/
theorem conjecture1 : Conjecture1Statement := by
  intro a ha hadm
  obtain ⟨t, ht, hlt⟩ := (eventually_violation ha).exists
  have hs := sstar_bounds ht
  have hm : (pair t ht).sstar ∈ Set.Icc 0 1 :=
    ⟨hs.1, hs.2.trans ((bound_le ht).trans (by nlinarith [ht.1, ht.2]))⟩
  have h := hadm (pair t ht)
  rw [phiInv_two_formula hm] at h
  exact not_le_of_gt hlt h

end BinaryPair
