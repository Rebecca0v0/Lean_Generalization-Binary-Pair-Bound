import BinaryPair.KLRange

/-! Bounds for the two deterministic alternative input laws, derived directly
from the supremum definition of the KL contraction coefficient. -/

namespace BinaryPair

/-- The defining contraction inequality, including zero input divergence.
Data processing supplies both the zero case and a bound on the ratio set. -/
theorem bernoulliKL_le_mul_sstar (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    bernoulliKL (B.c + B.k * x) B.q ≤ bernoulliKL x B.s * B.sstar := by
  rcases (bernoulliKL_nonneg hx hs).eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_mul] using (bernoulliKL_data_processing B hs hx).2
  have hne : x ≠ B.s := by
    intro he
    rw [he, bernoulliKL_self] at hpos
    exact lt_irrefl _ hpos
  apply (div_le_iff₀' hpos).mp
  rw [Pair.sstar, if_neg (not_or.mpr ⟨hs.1.ne', hs.2.ne⟩)]
  refine le_csSup ⟨1, ?_⟩ ⟨x, hx, hne, rfl⟩
  rintro _ ⟨y, hy, _, rfl⟩
  exact div_le_one_of_le₀ (bernoulliKL_data_processing B hs hy).2 (bernoulliKL_nonneg hy hs)

/-- Sum the contraction bounds at alternative inputs 0 and 1. Their input
divergences add to the negative log of the input variance. -/
theorem endpointKL_le_sstar (B : Pair) (hs : B.s ∈ Set.Ioo 0 1) :
    bernoulliKL B.c B.q + bernoulliKL (1 - B.d) B.q ≤
      -Real.log (B.s * (1 - B.s)) * B.sstar := by
  have h := add_le_add (bernoulliKL_le_mul_sstar B hs (Set.left_mem_Icc.mpr zero_le_one))
    (bernoulliKL_le_mul_sstar B hs (Set.right_mem_Icc.mpr zero_le_one))
  have hsum : bernoulliKL 0 B.s + bernoulliKL 1 B.s = -Real.log (B.s * (1 - B.s)) := by
    rw [Real.log_mul hs.1.ne' (sub_pos.mpr hs.2).ne']
    simp only [bernoulliKL, zero_mul, one_mul, zero_add, add_zero, sub_zero, sub_self,
      one_div, Real.log_inv]
    ring
  rwa [mul_zero, add_zero, show B.c + B.k * 1 = 1 - B.d by unfold Pair.k; ring,
    ← add_mul, hsum] at h

end BinaryPair
