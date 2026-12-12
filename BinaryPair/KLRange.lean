import BinaryPair.Definitions
import BinaryPair.KLBasic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Data processing for the binary KL coefficient

At either output, the new likelihood ratio is the conditional mean of the
input likelihood ratio. Applying convexity of x log x at each posterior gives
the upper bound. Applying it to the two output masses gives nonnegativity.
Both steps work with zero output masses.
-/

namespace BinaryPair

private noncomputable def logWeight (x : ℝ) : ℝ := x * Real.log x

private lemma logWeight_jensen {p r t : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    logWeight (p * r + (1 - p) * t) ≤ p * logWeight r + (1 - p) * logWeight t := by
  simpa only [smul_eq_mul, logWeight] using Real.convexOn_mul_log.2
    (show r ∈ Set.Ici (0 : ℝ) from hr) (show t ∈ Set.Ici (0 : ℝ) from ht)
    hp.1 (sub_nonneg.mpr hp.2) (by ring : p + (1 - p) = 1)

/-- On a null event the choice of likelihood ratio is immaterial. -/
private lemma scaled_kl_term {x y r : ℝ} (h : y * r = x) :
    x * Real.log (x / y) = y * logWeight r := by
  rw [← h]
  by_cases hy : y = 0
  · simp [hy]
  · rw [mul_div_cancel_left₀ _ hy, mul_assoc, logWeight]

/-- A change of input law cannot increase KL divergence at the output.
Only the reference input must be interior. -/
theorem bernoulliKL_data_processing (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    bernoulliKL (B.c + B.k * x) B.q ∈ Set.Icc 0 (bernoulliKL x B.s) := by
  let r := x / B.s
  let t := (1 - x) / (1 - B.s)
  let z := fun p : ℝ => p * r + (1 - p) * t
  have hr : 0 ≤ r := div_nonneg hx.1 hs.1.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hs.2.le)
  have hz {p : ℝ} (hp : p ∈ Set.Icc 0 1) : 0 ≤ z p :=
    add_nonneg (mul_nonneg hp.1 hr) (mul_nonneg (sub_nonneg.mpr hp.2) ht)
  have hrx : B.s * r = x := mul_div_cancel₀ _ hs.1.ne'
  have htx : (1 - B.s) * t = 1 - x := mul_div_cancel₀ _ (sub_pos.mpr hs.2).ne'
  have hu : B.q * z B.u = B.c + B.k * x := by
    unfold z
    rw [mul_add, ← mul_assoc, ← mul_assoc B.q, B.weighted_u, B.weighted_one_sub_u]
    unfold Pair.k
    linear_combination (1 - B.d) * hrx + B.c * htx
  have hv : (1 - B.q) * z B.v = 1 - (B.c + B.k * x) := by
    unfold z
    rw [mul_add, ← mul_assoc, ← mul_assoc (1 - B.q), B.weighted_v, B.weighted_one_sub_v]
    unfold Pair.k
    linear_combination B.d * hrx + (1 - B.c) * htx
  unfold bernoulliKL
  rw [scaled_kl_term hu, scaled_kl_term hv, scaled_kl_term hrx, scaled_kl_term htx]
  constructor
  · have h := logWeight_jensen B.q_mem (hz B.u_mem) (hz B.v_mem)
    rw [hu, hv, show B.c + B.k * x + (1 - (B.c + B.k * x)) = 1 by ring,
      show logWeight 1 = 0 by simp [logWeight]] at h
    exact h
  · have hm := B.posterior_mean
    simp only [Pair.expect, id_eq] at hm
    have h₁ := mul_le_mul_of_nonneg_left (logWeight_jensen B.u_mem hr ht) B.q_mem.1
    have h₂ := mul_le_mul_of_nonneg_left (logWeight_jensen B.v_mem hr ht)
      (sub_nonneg.mpr B.q_mem.2)
    unfold z
    linear_combination h₁ + h₂ + (logWeight r - logWeight t) * hm

/-- The concrete supremum lies in the unit interval for every binary pair. -/
theorem sstar_mem_formula (B : Pair) : B.sstar ∈ Set.Icc 0 1 := by
  unfold Pair.sstar
  split
  · norm_num
  next h =>
    have hs : B.s ∈ Set.Ioo 0 1 :=
      ⟨lt_of_le_of_ne B.hs.1 (Ne.symm (not_or.mp h).1), lt_of_le_of_ne B.hs.2 (not_or.mp h).2⟩
    constructor
    · apply Real.sSup_nonneg
      rintro _ ⟨x, hx, _, rfl⟩
      exact div_nonneg (bernoulliKL_data_processing B hs hx).1 (bernoulliKL_nonneg hx hs)
    · refine Real.sSup_le ?_ zero_le_one
      rintro _ ⟨x, hx, _, rfl⟩
      exact div_le_one_of_le₀ (bernoulliKL_data_processing B hs hx).2 (bernoulliKL_nonneg hx hs)

/-- A constant channel, or a deterministic input, has KL coefficient zero. -/
theorem independent_sstar_formula (B : Pair) (h : B.independent) : B.sstar = 0 := by
  refine le_antisymm ?_ (sstar_mem_formula B).1
  unfold Pair.sstar
  split
  · exact le_rfl
  next hs =>
    have hk : B.k = 0 := (Or.resolve_left h (not_or.mp hs).1).resolve_left (not_or.mp hs).2
    apply Real.sSup_nonpos
    rintro _ ⟨x, _, _, rfl⟩
    simp [Pair.q, hk, bernoulliKL_self]

end BinaryPair
