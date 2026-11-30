import BinaryPair.Examples

/-!
# Explicitly unproved statements

These are propositions (definitions), NOT axioms and NOT theorems. In particular
neither one becomes available to the proved development by importing this file.
-/
namespace BinaryPair

noncomputable def counterexampleExcess (a : ℝ) : ℝ :=
  counterexample.entropy (phi a) - profile a (1 / 2)

/-- The analytic content of Proposition 3. The decimal approximation is omitted:
a numerical tolerance would have to be specified and certified separately. -/
def Proposition3Statement : Prop :=
  ContinuousOn counterexampleExcess (Set.Icc (1 / 2) 2) ∧
  StrictAntiOn counterexampleExcess (Set.Icc (1 / 2) 2) ∧
  ∃! a : ℝ, a ∈ Set.Icc (1 / 2) 2 ∧ counterexampleExcess a = 0

/-- Conjecture 1 is deliberately not asserted as a theorem. -/
def Conjecture1Statement : Prop :=
  ∀ a ∈ Set.Ico (1 / 2 : ℝ) 1, ¬ Admissible a 2

/-- What the strict-decrease assertion would imply below a certified root.
The unproved premise is visible in the theorem's type. -/
theorem violation_below_root
    (hmono : StrictAntiOn counterexampleExcess (Set.Icc (1 / 2) 2))
    {a r : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) (hr : r ∈ Set.Icc (1 / 2) 2)
    (har : a < r) (hroot : counterexampleExcess r = 0) :
    profile a counterexample.sstar < counterexample.entropy (phi a) := by
  have h := hmono ha hr har
  rw [hroot] at h
  unfold counterexampleExcess at h
  rw [counterexample_sstar]
  linarith

end BinaryPair
