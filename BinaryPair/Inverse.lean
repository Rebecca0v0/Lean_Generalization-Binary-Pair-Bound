import BinaryPair.Quadratic
import BinaryPair.SpatialContinuity
import BinaryPair.SpatialOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# Range and inverse of the decreasing branch

The endpoint formulas and the branch order imply the full range bound by
reflection. Continuity then gives a preimage of each value in [0,1], and
strict decrease identifies it with the infimum in the definition of phiInv.
-/

namespace BinaryPair.ChenNair

theorem phi_zero {a : ℝ} (ha : 0 < a) : phi a 0 = 1 :=
  phi_zero_formula ha

theorem phi_half {a : ℝ} (ha : 0 < a) : phi a (1 / 2) = 0 :=
  phi_half_formula ha

theorem phi_symm {a p : ℝ} (_ha : 0 < a) (_hp : p ∈ Set.Icc 0 1) :
    phi a (1 - p) = phi a p :=
  phi_symm_formula a p

theorem phi_strictAnti {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (phi a) (Set.Icc 0 (1 / 2)) :=
  phi_strictAnti_formula ha

theorem phi_two {p : ℝ} (_hp : p ∈ Set.Icc 0 1) : phi 2 p = (2 * p - 1) ^ 2 :=
  phi_two_formula p

theorem phi_hellinger {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    phi (1 / 2) p = 1 - 2 * Real.sqrt (p * (1 - p)) :=
  phi_hellinger_formula hp

/-- The normalized range holds on both sides of the balanced input. -/
theorem phi_mem {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc 0 1) :
    phi a p ∈ Set.Icc 0 1 := by
  have hbranch (x : ℝ) (hx : x ∈ Set.Icc 0 (1 / 2)) : phi a x ∈ Set.Icc 0 1 := by
    have h := (phi_strictAnti ha).antitoneOn
    have lo := h hx (Set.right_mem_Icc.mpr (by norm_num)) hx.2
    have hi := h (Set.left_mem_Icc.mpr (by norm_num)) hx hx.1
    rw [phi_half ha] at lo
    rw [phi_zero ha] at hi
    exact ⟨lo, hi⟩
  rcases le_total p (1 / 2) with h | h
  · exact hbranch p ⟨hp.1, h⟩
  · rw [← phi_symm ha hp]
    exact hbranch (1 - p) ⟨sub_nonneg.mpr hp.2, by linarith⟩

/-- A point in the decreasing branch is least among all preimages on it. -/
theorem left_inverse {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc 0 (1 / 2)) :
    phiInv a (phi a p) = p := by
  unfold phiInv
  apply IsLeast.csInf_eq
  refine ⟨⟨hp, rfl⟩, ?_⟩
  rintro q ⟨hq, he⟩
  by_contra h
  exact (phi_strictAnti ha hq hp (lt_of_not_ge h)).ne he.symm

private theorem inv_spec {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc 0 1) :
    phiInv a t ∈ Set.Icc 0 (1 / 2) ∧ phi a (phiInv a t) = t := by
  have hc : ContinuousOn (phi a) (Set.Icc 0 (1 / 2)) :=
    (phi_continuousOn_probability ha).mono
      (fun _ hp => ⟨hp.1, by linarith [hp.2]⟩)
  have him := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
  rw [phi_half ha, phi_zero ha] at him
  obtain ⟨p, hp, rfl⟩ := him ht
  rw [left_inverse ha hp]
  exact ⟨hp, rfl⟩

theorem inv_mem {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc 0 1) :
    phiInv a t ∈ Set.Icc 0 (1 / 2) :=
  (inv_spec ha ht).1

theorem right_inverse {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc 0 1) :
    phi a (phiInv a t) = t :=
  (inv_spec ha ht).2

end BinaryPair.ChenNair
