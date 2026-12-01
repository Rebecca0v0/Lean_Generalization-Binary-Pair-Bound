import BinaryPair.CertificatePrograms
import BinaryPair.IntervalCertificate

/-!
# Checked rows and their analytic interpretation

Each row contains only rational data, logarithm hints, and a proof that the
executable checker accepts it. The theorems below connect successful checks
to the actual excess and its actual derivative on every real point of a cell.
-/
namespace BinaryPair.Certificate

deriving instance DecidableEq for IntervalCertificate.DerivativeCell
deriving instance DecidableEq for IntervalCertificate.BoundaryCell

structure DerivativeProof where
  cell : IntervalCertificate.DerivativeCell
  regular : Bool
  hints : List Interval
  checked :
    (if regular then 0 < cell.lower ∧ cell.upper < 2
      else 0 < cell.lower ∧ (cell.upper < 1 ∨ 1 < cell.lower)) ∧
    Expr.Checks (intervalEnv ⟨cell.lower, cell.upper⟩)
      (derivativeProgram regular hints) ⟨cell.derivativeLower, cell.derivativeUpper⟩

structure BoundaryProof where
  cell : IntervalCertificate.BoundaryCell
  hints : List Interval
  checked :
    (0 < cell.alpha ∧ cell.alpha < 2) ∧
    Expr.Checks (intervalEnv (Interval.point cell.alpha))
      (valueProgram hints) ⟨cell.valueLower, cell.valueUpper⟩

/-- A checked derivative row bounds the derivative at all real arguments
in its cell, including irrational points and shared endpoints. -/
theorem DerivativeProof.sound (d : DerivativeProof) {a : ℝ}
    (ha : a ∈ Set.Icc (d.cell.lower : ℝ) (d.cell.upper : ℝ)) :
    deriv counterexampleExcess a ∈
      Set.Icc (d.cell.derivativeLower : ℝ) (d.cell.derivativeUpper : ℝ) := by
  have harg : (⟨d.cell.lower, d.cell.upper⟩ : Interval).Mem a := ha
  have hmem := Expr.checks_sound (intervalEnv_sound harg) d.checked.2
  rw [derivativeProgram_denote] at hmem
  cases hreg : d.regular with
  | false =>
    have hdomain : 0 < d.cell.lower ∧ (d.cell.upper < 1 ∨ 1 < d.cell.lower) := by
      simpa [hreg] using d.checked.1
    have ha0 : 0 < a := lt_of_lt_of_le (by exact_mod_cast hdomain.1) ha.1
    have ha1 : a ≠ 1 := by
      rcases hdomain.2 with hleft | hright
      · have hu : (d.cell.upper : ℝ) < 1 := by exact_mod_cast hleft
        exact ne_of_lt (ha.2.trans_lt hu)
      · have hl : (1 : ℝ) < d.cell.lower := by exact_mod_cast hright
        exact ne_of_gt (hl.trans_le ha.1)
    rw [(hasDerivAt_counterexampleExcess_direct ha0 ha1).deriv]
    simpa [hreg] using hmem
  | true =>
    have hdomain : 0 < d.cell.lower ∧ d.cell.upper < 2 := by
      simpa [hreg] using d.checked.1
    have ha02 : a ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨lt_of_lt_of_le (by exact_mod_cast hdomain.1) ha.1,
        lt_of_le_of_lt ha.2 (by exact_mod_cast hdomain.2)⟩
    rw [(hasDerivAt_counterexampleExcess_regular ha02).deriv]
    simpa [hreg] using hmem

/-- A checked boundary row encloses the literal excess at its rational input. -/
theorem BoundaryProof.sound (d : BoundaryProof) :
    counterexampleExcess (d.cell.alpha : ℝ) ∈
      Set.Icc (d.cell.valueLower : ℝ) (d.cell.valueUpper : ℝ) := by
  have hmem := Expr.checks_sound
    (intervalEnv_sound (Interval.mem_point d.cell.alpha)) d.checked.2
  have ha : (d.cell.alpha : ℝ) ∈ Set.Ioo (0 : ℝ) 2 :=
    ⟨by exact_mod_cast d.checked.1.1, by exact_mod_cast d.checked.1.2⟩
  rw [valueProgram_denote, excessRegular_eq ha] at hmem
  exact hmem

end BinaryPair.Certificate
