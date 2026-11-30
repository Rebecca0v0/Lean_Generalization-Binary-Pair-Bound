import BinaryPair.AnalyticExcess

/-!
# An exact critical index without a decimal oracle

The unique crossing determines the sign of the explicit Z-channel's excess.
This establishes its exact failure interval without assuming that the magnitude
of the unnormalized excess is strictly decreasing on the entire index range.
-/
namespace BinaryPair

noncomputable def criticalIndex : ℝ := Classical.choose counterexampleExcess_exists_zero

lemma criticalIndex_mem : criticalIndex ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  (Classical.choose_spec counterexampleExcess_exists_zero).1

lemma criticalIndex_zero : counterexampleExcess criticalIndex = 0 :=
  (Classical.choose_spec counterexampleExcess_exists_zero).2

lemma criticalIndex_mem_full : criticalIndex ∈ Set.Icc (1 / 2 : ℝ) 2 :=
  ⟨criticalIndex_mem.1.le, by linarith [criticalIndex_mem.2]⟩

lemma normalizedCounterexampleExcess_zero_iff {a : ℝ} (ha : 0 < a) :
    normalizedCounterexampleExcess a = 0 ↔ counterexampleExcess a = 0 := by
  unfold normalizedCounterexampleExcess
  rw [div_eq_iff (ne_of_gt (counterexample_factor_pos ha)), zero_mul]

lemma normalized_criticalIndex_zero : normalizedCounterexampleExcess criticalIndex = 0 :=
  (normalizedCounterexampleExcess_zero_iff (by linarith [criticalIndex_mem.1])).mpr
    criticalIndex_zero

/-- The counterexample violates the bound at every index below its unique root. -/
theorem counterexampleExcess_pos_below {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2)
    (har : a < criticalIndex) : 0 < counterexampleExcess a := by
  have ha0 : 0 < a := by linarith [ha.1]
  have horder := normalizedCounterexampleExcess_antitone ha criticalIndex_mem_full har.le
  rw [normalized_criticalIndex_zero] at horder
  by_contra hnot
  have hnonpos := (normalizedCounterexampleExcess_nonpos_iff ha0).mpr (le_of_not_gt hnot)
  have hzero : counterexampleExcess a = 0 :=
    (normalizedCounterexampleExcess_zero_iff ha0).mp (le_antisymm hnonpos horder)
  have heq := counterexampleExcess_unique_zero ha criticalIndex_mem_full hzero criticalIndex_zero
  linarith

/-- At every larger admissible index the same pair satisfies the bound strictly. -/
theorem counterexampleExcess_neg_above {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2)
    (hra : criticalIndex < a) : counterexampleExcess a < 0 := by
  have ha0 : 0 < a := by linarith [ha.1]
  have horder := normalizedCounterexampleExcess_antitone criticalIndex_mem_full ha hra.le
  rw [normalized_criticalIndex_zero] at horder
  have hnonpos := (normalizedCounterexampleExcess_nonpos_iff ha0).mp horder
  rcases lt_or_eq_of_le hnonpos with hlt | heq
  · exact hlt
  · have he := counterexampleExcess_unique_zero ha criticalIndex_mem_full heq criticalIndex_zero
    linarith

/-- The exact sign criterion corresponding to the failure interval in Prop. 3. -/
theorem counterexampleExcess_pos_iff {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    0 < counterexampleExcess a ↔ a < criticalIndex := by
  constructor
  · intro hpos
    by_contra hnot
    rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hlt
    · rw [← heq, criticalIndex_zero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    · have := counterexampleExcess_neg_above ha hlt
      linarith
  · exact counterexampleExcess_pos_below ha

/-- The critical index is the only equality point in the full parameter range. -/
theorem counterexampleExcess_zero_iff {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    counterexampleExcess a = 0 ↔ a = criticalIndex := by
  constructor
  · intro hzero
    exact counterexampleExcess_unique_zero ha criticalIndex_mem_full hzero criticalIndex_zero
  · rintro rfl
    exact criticalIndex_zero

/-- A rigorous interval of universal-bound failures; the endpoint is defined
exactly, not by the unverified decimal 0.87301. -/
theorem failure_below_criticalIndex {a : ℝ} (ha : a ∈ Set.Ico (1 / 2) criticalIndex) :
    ¬ Admissible a 2 := by
  apply counterexampleExcess_pos_not_admissible
  apply counterexampleExcess_pos_below ⟨ha.1, by linarith [ha.2, criticalIndex_mem.2]⟩ ha.2

/-- Continuity and the unique-zero clause are now proved. Consequently the
only remaining qualitative clause of the manuscript's full Proposition 3 is
strict anti-monotonicity of the unnormalized excess. -/
theorem proposition3_iff_strictAnti : Proposition3Statement ↔
    StrictAntiOn counterexampleExcess (Set.Icc (1 / 2) 2) := by
  constructor
  · intro h
    exact h.2.1
  · intro h
    exact ⟨counterexampleExcess_continuousOn, h, counterexampleExcess_existsUnique_zero⟩

end BinaryPair
