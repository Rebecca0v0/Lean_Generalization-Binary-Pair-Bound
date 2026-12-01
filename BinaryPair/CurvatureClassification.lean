import BinaryPair.CurvatureBoundary
import BinaryPair.CurvatureStrict

/-!
# The boundedness classification in equation (18)

The upper range has an attained maximum of one. Below the Shannon index the
curvature ratio is unbounded, so the statement is expressed using `IsGreatest`
and boundedness rather than a real supremum of an unbounded set.
-/
namespace BinaryPair
noncomputable section

def curvatureRange (a : ℝ) : Set ℝ :=
  {z | ∃ p ∈ Set.Ioo (0 : ℝ) 1, z = curvatureRatio a p}

/-- Every parameter in the upper range has maximum one, attained at the
balanced input. Uniqueness is a separate assertion, with a Shannon exception. -/
theorem curvatureRatio_maximum {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) :
    IsGreatest (curvatureRange a) 1 := by
  constructor
  · exact ⟨1 / 2, by norm_num,
      (curvatureRatio_half (by linarith [ha.1] : 0 < a)).symm⟩
  · rintro z ⟨p, hp, rfl⟩
    exact curvatureRatio_le_one ha hp

/-- Equation (18), stated as an attained maximum within the family's range.
No real-valued supremum is assigned to the unbounded lower range. -/
theorem curvatureRatio_maximum_iff {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    IsGreatest (curvatureRange a) 1 ↔ 1 ≤ a := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨p, hp, hgt⟩ := curvatureRatio_unbounded ⟨ha0, lt_of_not_ge hnot⟩ 1
    exact (not_le_of_gt hgt) (h.2 ⟨p, hp, rfl⟩)
  · intro ha1
    exact curvatureRatio_maximum ⟨ha1, ha2⟩

/-- The same threshold distinguishes bounded from unbounded curvature. -/
theorem curvatureRange_bddAbove_iff {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    BddAbove (curvatureRange a) ↔ 1 ≤ a := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra hnot
    obtain ⟨p, hp, hgt⟩ := curvatureRatio_unbounded ⟨ha0, lt_of_not_ge hnot⟩ M
    exact (not_le_of_gt hgt) (hM ⟨p, hp, rfl⟩)
  · intro ha1
    exact ⟨1, (curvatureRatio_maximum ⟨ha1, ha2⟩).2⟩

/-- A pointwise formulation of the sharp unit bound. -/
theorem curvatureRatio_unitBound_iff {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, curvatureRatio a p ≤ 1) ↔ 1 ≤ a := by
  constructor
  · intro h
    by_contra hnot
    exact curvatureRatio_not_le_one ⟨ha0, lt_of_not_ge hnot⟩ h
  · intro ha1 p hp
    exact curvatureRatio_le_one ⟨ha1, ha2⟩ hp

/-- The complete equality classification, explicitly retaining the Shannon
member whose ratio is one at every interior probability. -/
theorem curvatureRatio_eq_one_iff_shannon_or_half {a p : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio a p = 1 ↔ a = 1 ∨ p = 1 / 2 := by
  by_cases ha1 : a = 1
  · subst a
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact curvatureRatio_one hp
  · have hagt : 1 < a := lt_of_le_of_ne ha.1 (Ne.symm ha1)
    rw [curvatureRatio_eq_one_iff ⟨hagt, ha.2⟩ hp]
    simp only [ha1, false_or]

end
end BinaryPair
