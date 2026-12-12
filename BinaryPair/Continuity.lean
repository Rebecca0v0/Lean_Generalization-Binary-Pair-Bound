import BinaryPair.OpenStatements
import BinaryPair.ShannonLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parameter continuity and a rigorous crossing

Away from the removable point alpha = 1, continuity follows directly from
formula (5). At alpha = 1, `ShannonLimit.lean` proves the limit in
Chen--Nair, Remark 6 by factoring the expression into continuous divided differences.
No numerical estimates or monotonicity of the excess are used.
-/

namespace BinaryPair
open Filter Topology

/-- The explicit Renyi formula is continuous in its index away from one.
The endpoints p = 0 and p = 1 are included. -/
theorem phi_continuousAt_parameter_ne_one {a p : ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hp : p ∈ Set.Icc 0 1) :
    ContinuousAt (fun b : ℝ => phi b p) a := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hden : 1 - a ≠ 0 := by intro h; apply ha1; linarith
  have hden' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hp_cont : ContinuousAt (fun b : ℝ => Real.rpow p b) a :=
    Real.continuousAt_const_rpow' ha0
  have hp'_cont : ContinuousAt (fun b : ℝ => Real.rpow (1 - p) b) a :=
    Real.continuousAt_const_rpow' ha0
  have hsum_pos : 0 < Real.rpow p a + Real.rpow (1 - p) a := by
    by_cases hp0 : p = 0
    · simp [hp0, Real.zero_rpow ha0]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp_pos a)
        (Real.rpow_nonneg (sub_nonneg.mpr hp.2) a)
  have hexponent : ContinuousAt
      (fun b : ℝ => (Real.log b / Real.log 2) / (b - 1)) a :=
    ((Real.continuousAt_log ha0).div continuousAt_const hlog).div
      (continuousAt_id.sub continuousAt_const) hden'
  have hpower : ContinuousAt
      (fun b : ℝ => Real.rpow (Real.rpow p b + Real.rpow (1 - p) b)
        ((Real.log b / Real.log 2) / (b - 1))) a :=
    (hp_cont.add hp'_cont).rpow hexponent (Or.inl (ne_of_gt hsum_pos))
  have hformula : ContinuousAt
      (fun b : ℝ => 1 - b / (1 - b) *
        (Real.rpow (Real.rpow p b + Real.rpow (1 - p) b)
          ((Real.log b / Real.log 2) / (b - 1)) - 1)) a :=
    continuousAt_const.sub
      ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) hden).mul
        (hpower.sub continuousAt_const))
  apply hformula.congr
  filter_upwards [isOpen_ne.mem_nhds ha1] with b hb
  simp only [phi, if_neg hb]

/-- The index dependence is continuous at every positive index, including one. -/
theorem phi_continuousAt_parameter {a p : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Icc 0 1) : ContinuousAt (fun b : ℝ => phi b p) a := by
  by_cases ha1 : a = 1
  · subst a
    exact ChenNair.phi_continuousAt_one hp
  · exact phi_continuousAt_parameter_ne_one ha ha1 hp

/-- Parameter continuity on the positive index range. -/
theorem phi_continuousOn_parameter {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ContinuousOn (fun a : ℝ => phi a p) (Set.Ioi 0) := by
  intro a ha
  exact (phi_continuousAt_parameter ha hp).continuousWithinAt

/-- The excess is continuous at every positive parameter. -/
theorem counterexampleExcess_continuousAt {a : ℝ} (ha : 0 < a) :
    ContinuousAt counterexampleExcess a := by
  have hu := phi_continuousAt_parameter ha counterexample.u_mem
  have hv := phi_continuousAt_parameter ha counterexample.v_mem
  have hs := phi_continuousAt_parameter ha counterexample.hs
  have hp := profile_input_mem (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hb := phi_continuousAt_parameter ha
    (show (1 - Real.sqrt (1 / 2 : ℝ)) / 2 ∈ Set.Icc 0 1 from
      ⟨hp.1, by linarith [hp.2]⟩)
  exact (((continuousAt_const.mul hu).add
    (continuousAt_const.mul hv)).sub hs).sub hb

/-- The continuity clause of Proposition 3, including alpha = 1.
Strict decrease is not required for this statement. -/
theorem counterexampleExcess_continuousOn :
    ContinuousOn counterexampleExcess (Set.Icc (1 / 2) 2) := by
  intro a ha
  exact (counterexampleExcess_continuousAt (by linarith [ha.1])).continuousWithinAt

lemma counterexample_not_independent : ¬ counterexample.independent := by
  change ¬ ((1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 ∨
    1 - (Real.sqrt (2 : ℝ) - 1) - 0 = 0)
  intro h
  rcases h with h | h | h <;> nlinarith [sqrt_two_bounds.2]

lemma counterexample_not_dsbs : ¬ counterexample.dsbs := by
  change ¬ ((1 / 2 : ℝ) = 1 / 2 ∧ Real.sqrt (2 : ℝ) - 1 = 0)
  rintro ⟨_, h⟩
  nlinarith [sqrt_two_bounds.1]

/-- The positive endpoint sign is the exact radical counterexample. -/
theorem counterexampleExcess_half_pos : 0 < counterexampleExcess (1 / 2) := by
  have h := counterexample_violation
  rw [counterexample_sstar] at h
  exact sub_pos.mpr h

/-- The negative sign at alpha = 1 follows strictly from Guo's equality
characterization, not from a decimal evaluation of mutual information. -/
theorem counterexampleExcess_one_neg : counterexampleExcess 1 < 0 := by
  have h := Guo.sharp counterexample
  have hne : counterexample.entropy (phi 1) ≠ profile 1 counterexample.sstar := by
    intro he
    rcases (Guo.sharp_eq_iff counterexample).mp he with hi | hd
    · exact counterexample_not_independent hi
    · exact counterexample_not_dsbs hd
  have hstrict : counterexample.entropy (phi 1) < profile 1 counterexample.sstar := by
    rcases lt_or_eq_of_le h with hl | he
    · exact hl
    · exact False.elim (hne he)
  rw [counterexample_sstar] at hstrict
  exact sub_neg.mpr hstrict

/-- The concrete pair is strictly below the bound on the entire certified
index range [1,2], since it is neither independent nor a DSBS. -/
theorem counterexampleExcess_neg_of_one_le {a : ℝ} (ha : a ∈ Set.Icc 1 2) :
    counterexampleExcess a < 0 := by
  have hb := theorem1 counterexample ha
  have hne : counterexample.entropy (phi a) ≠ profile a counterexample.sstar := by
    intro he
    rcases (theorem1_eq_iff counterexample ha).mp he with hi | hd
    · exact counterexample_not_independent hi
    · exact counterexample_not_dsbs hd
  have hstrict : counterexample.entropy (phi a) < profile a counterexample.sstar := by
    rcases lt_or_eq_of_le hb with hl | he
    · exact hl
    · exact False.elim (hne he)
  rw [counterexample_sstar] at hstrict
  exact sub_neg.mpr hstrict

/-- At least one exact crossing exists strictly between one half and one.
This proves existence only; it does not assert the unproved strict monotonicity
or unique-root clause of Proposition 3. -/
theorem counterexampleExcess_exists_zero :
    ∃ a ∈ Set.Ioo (1 / 2 : ℝ) 1, counterexampleExcess a = 0 := by
  have hc : ContinuousOn counterexampleExcess (Set.Icc (1 / 2) 1) :=
    counterexampleExcess_continuousOn.mono (by
      intro a ha
      exact ⟨ha.1, by linarith [ha.2]⟩)
  exact intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1) hc
    ⟨counterexampleExcess_one_neg, counterexampleExcess_half_pos⟩

/-- A positive excess at the explicit pair refutes the universal assertion. -/
theorem counterexampleExcess_pos_not_admissible {a : ℝ}
    (hpos : 0 < counterexampleExcess a) : ¬ Admissible a 2 := by
  intro h
  have hb := h counterexample
  rw [phiInv_two (Guo.sstar_mem counterexample)] at hb
  change counterexample.entropy (phi a) ≤ profile a counterexample.sstar at hb
  rw [counterexample_sstar] at hb
  exact (not_le_of_gt (sub_pos.mp hpos)) hb

/-- A genuine interval of failures follows from continuity and the exact
half-index violation, without assuming the numerical claim of Proposition 3.
The endpoint is existential; no uncertified decimal threshold is asserted. -/
theorem failure_interval_near_half :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ a ∈ Set.Ico (1 / 2 : ℝ) (1 / 2 + δ), ¬ Admissible a 2 := by
  have hc := counterexampleExcess_continuousAt
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have he : {a : ℝ | 0 < counterexampleExcess a} ∈ 𝓝 (1 / 2 : ℝ) :=
    hc.preimage_mem_nhds (Ioi_mem_nhds counterexampleExcess_half_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro a ha
  have hdist : dist a (1 / 2 : ℝ) < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha.1)]
    have := min_le_left ε (1 / 2 : ℝ)
    linarith [ha.2]
  exact counterexampleExcess_pos_not_admissible (hball hdist)

end BinaryPair
