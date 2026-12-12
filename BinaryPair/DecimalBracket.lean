import BinaryPair.CertificateBoundary

/-!
# Certified location of the critical index

The four point enclosures and the qualitative sign theorem suffice.
This module can be built without replaying the derivative partition.
-/

namespace BinaryPair
open Certificate

/-- The four recorded value intervals enclose the literal excess. -/
theorem counterexampleExcess_boundarySoundness :
    IntervalCertificate.BoundarySoundness counterexampleExcess := by
  intro c hc
  have hmem : c ∈ boundaryProofs.map BoundaryProof.cell := by
    rw [boundaryProofs_cells_eq]
    exact hc
  obtain ⟨d, hd, hdc⟩ := List.mem_map.mp hmem
  subst c
  exact d.sound

/-- The critical index lies in the exact rational interval
`0.87301452 < criticalIndex < 0.87301453`. -/
theorem criticalIndex_decimal_bracket :
    (87301452 / 100000000 : ℝ) < criticalIndex ∧
      criticalIndex < (87301453 / 100000000 : ℝ) :=
  IntervalCertificate.criticalIndex_bracket_of_boundarySoundness
    counterexampleExcess_boundarySoundness

/-- The paper's quoted five-decimal value has error strictly below half a
unit in its last displayed decimal place. -/
theorem criticalIndex_five_decimal_accuracy :
    |criticalIndex - (87301 / 100000 : ℝ)| < 1 / 200000 := by
  obtain ⟨hl, hu⟩ := criticalIndex_decimal_bracket
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end BinaryPair
