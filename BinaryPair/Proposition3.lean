import BinaryPair.CertificateReplay

/-!
# Proposition 3 and its certified numerical threshold

Every recorded derivative interval and all four boundary values are connected
to the actual functions by the checked expression evaluator. The finite rows
cover the original partition exactly, so the formerly explicit soundness
obligations are discharged here without an external numerical oracle.
-/
namespace BinaryPair
open Certificate

/-- Analytic soundness of all 362 derivative enclosures in the original
certificate, proved from the checked rows and their expression semantics. -/
theorem counterexampleExcess_derivativeSoundness :
    IntervalCertificate.DerivativeSoundness counterexampleExcess := by
  intro c hc a ha
  have hmem : c ∈ derivativeProofs.map DerivativeProof.cell := by
    rw [derivativeProofs_cells_eq]
    exact hc
  obtain ⟨d, hd, hdc⟩ := List.mem_map.mp hmem
  subst c
  exact (d.sound ha).2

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

/-- The derivative is strictly negative throughout the open index interval,
including the removable Shannon index. -/
theorem counterexampleExcess_deriv_neg {a : ℝ}
    (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 2) : deriv counterexampleExcess a < 0 :=
  IntervalCertificate.deriv_neg_of_soundness
    counterexampleExcess_derivativeSoundness ha

/-- The full, unnormalized excess is strictly decreasing on `[1/2,2]`. -/
theorem counterexampleExcess_strictAnti :
    StrictAntiOn counterexampleExcess (Set.Icc (1 / 2 : ℝ) 2) :=
  IntervalCertificate.strictAnti_of_derivativeSoundness
    counterexampleExcess_continuousOn counterexampleExcess_derivativeSoundness

/-- Proposition 3: continuity, strict decrease, and exactly one zero. -/
theorem proposition3 : Proposition3Statement :=
  IntervalCertificate.proposition3_of_derivativeSoundness
    counterexampleExcess_derivativeSoundness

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
