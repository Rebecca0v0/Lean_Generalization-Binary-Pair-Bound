import BinaryPair.Threshold

/-!
# Strict order up to the critical index

The normalized excess is analytic and nonconstant on `(0,1)`. Its known
non-strict order therefore becomes strict on `[1/2,1)`. Multiplication by the
positive, nonincreasing normalization factor preserves strict decrease while
the normalized excess is nonnegative, namely through the critical index.

This does not assert strict decrease of the raw excess above its zero.
-/
namespace BinaryPair
open Filter Topology

/-- The normalization factor does not vanish, so the normalized excess is
analytic wherever the two explicit family terms are analytic. -/
theorem normalizedCounterexampleExcess_analyticOn :
    AnalyticOnNhd ℝ normalizedCounterexampleExcess (Set.Ioo 0 1) := by
  intro a ha
  have hr : counterexampleR ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨counterexampleR_mem.1.le, by linarith [counterexampleR_mem.2]⟩
  have hden : AnalyticAt ℝ (fun b : ℝ => 1 - phi b counterexampleR) a :=
    analyticAt_const.sub
      (phi_analyticAt_parameter_ne_one ha.1 (ne_of_lt ha.2) hr)
  exact (counterexampleExcess_analyticOn a ha).fun_div hden
    (ne_of_gt (counterexample_factor_pos ha.1))

/-- A constant interval would, by analytic continuation, contain both the
positive half-index value and the zero at the critical index. -/
theorem normalizedCounterexampleExcess_no_constant_interval {r s c : ℝ}
    (hr : 0 < r) (hs : s < 1) (hrs : r < s)
    (hconstant : ∀ a ∈ Set.Ioo r s, normalizedCounterexampleExcess a = c) :
    False := by
  have han : AnalyticOnNhd ℝ
      (fun a : ℝ => normalizedCounterexampleExcess a - c) (Set.Ioo 0 1) := by
    intro a ha
    exact (normalizedCounterexampleExcess_analyticOn a ha).sub analyticAt_const
  have hmid : (r + s) / 2 ∈ Set.Ioo r s := by constructor <;> linarith
  have hmid01 : (r + s) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith
  have he : (fun a : ℝ => normalizedCounterexampleExcess a - c)
      =ᶠ[𝓝 ((r + s) / 2)] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with a ha
    change normalizedCounterexampleExcess a - c = 0
    rw [hconstant a ha, sub_self]
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioo hmid01 he
  have hhalf : normalizedCounterexampleExcess (1 / 2) - c = 0 :=
    hall (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  have hroot : normalizedCounterexampleExcess criticalIndex - c = 0 :=
    hall (show criticalIndex ∈ Set.Ioo (0 : ℝ) 1 from
      ⟨by linarith [criticalIndex_mem.1], criticalIndex_mem.2⟩)
  rw [normalized_criticalIndex_zero] at hroot
  have hpos : 0 < normalizedCounterexampleExcess (1 / 2) :=
    (normalizedCounterexampleExcess_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      counterexampleExcess_half_pos
  linarith

/-- Non-strict order and the analytic identity theorem give strict decrease
of the normalized excess below one. -/
theorem normalizedCounterexampleExcess_strictAnti :
    StrictAntiOn normalizedCounterexampleExcess (Set.Ico (1 / 2) 1) := by
  intro a ha b hb hab
  have ha' : a ∈ Set.Icc (1 / 2) 2 := ⟨ha.1, by linarith [ha.2]⟩
  have hb' : b ∈ Set.Icc (1 / 2) 2 := ⟨hb.1, by linarith [hb.2]⟩
  have horder := normalizedCounterexampleExcess_antitone ha' hb' hab.le
  rcases lt_or_eq_of_le horder with hlt | heq
  · exact hlt
  · apply False.elim
    apply normalizedCounterexampleExcess_no_constant_interval
      (c := normalizedCounterexampleExcess a) (by linarith [ha.1] : 0 < a) hb.2 hab
    intro t ht
    have ht' : t ∈ Set.Icc (1 / 2) 2 :=
      ⟨ha.1.trans ht.1.le, ht.2.le.trans hb'.2⟩
    have hlo := normalizedCounterexampleExcess_antitone ht' hb' ht.2.le
    have hhi := normalizedCounterexampleExcess_antitone ha' ht' ht.1.le
    rw [heq] at hlo
    exact le_antisymm hhi hlo

/-- The positive factor used to normalize the excess is nonincreasing. -/
theorem counterexample_factor_antitone :
    AntitoneOn (fun a : ℝ => 1 - phi a counterexampleR) (Set.Icc (1 / 2) 2) := by
  intro a ha b hb hab
  have hr : counterexampleR ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨counterexampleR_mem.1.le, by linarith [counterexampleR_mem.2]⟩
  exact sub_le_sub_left (phi_parameter_mono ha.1 hab hb.2 hr) 1

/-- Recovering the raw excess by its positive normalization factor. -/
theorem counterexampleExcess_factorization {a : ℝ} (ha : 0 < a) :
    counterexampleExcess a =
      (1 - phi a counterexampleR) * normalizedCounterexampleExcess a := by
  unfold normalizedCounterexampleExcess
  field_simp [ne_of_gt (counterexample_factor_pos ha)]
  <;> ring

/-- Strict decrease of the raw excess holds throughout its nonnegative
branch, including the critical index itself. -/
theorem counterexampleExcess_strictAnti_before_critical :
    StrictAntiOn counterexampleExcess (Set.Icc (1 / 2) criticalIndex) := by
  intro a ha b hb hab
  have ha' : a ∈ Set.Icc (1 / 2) 2 :=
    ⟨ha.1, ha.2.trans criticalIndex_mem_full.2⟩
  have hb' : b ∈ Set.Icc (1 / 2) 2 :=
    ⟨hb.1, hb.2.trans criticalIndex_mem_full.2⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hnlt := normalizedCounterexampleExcess_strictAnti
    (show a ∈ Set.Ico (1 / 2) 1 from ⟨ha.1, ha.2.trans_lt criticalIndex_mem.2⟩)
    (show b ∈ Set.Ico (1 / 2) 1 from ⟨hb.1, hb.2.trans_lt criticalIndex_mem.2⟩) hab
  have hnb := normalizedCounterexampleExcess_antitone hb' criticalIndex_mem_full hb.2
  rw [normalized_criticalIndex_zero] at hnb
  have hf := counterexample_factor_antitone ha' hb' hab.le
  rw [counterexampleExcess_factorization ha0, counterexampleExcess_factorization hb0]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf hnb)
    (mul_lt_mul_of_pos_left hnlt (counterexample_factor_pos ha0))

/-- The remaining strict-order obligation is confined to the nonpositive
branch. Cross-branch comparisons already follow from the exact sign theorem. -/
theorem counterexampleExcess_strictAnti_iff_after_critical :
    StrictAntiOn counterexampleExcess (Set.Icc (1 / 2) 2) ↔
      StrictAntiOn counterexampleExcess (Set.Icc criticalIndex 2) := by
  constructor
  · intro h a ha b hb hab
    exact h ⟨criticalIndex_mem_full.1.trans ha.1, ha.2⟩
      ⟨criticalIndex_mem_full.1.trans hb.1, hb.2⟩ hab
  · intro h a ha b hb hab
    by_cases hbcrit : b ≤ criticalIndex
    · exact counterexampleExcess_strictAnti_before_critical
        ⟨ha.1, hab.le.trans hbcrit⟩ ⟨hb.1, hbcrit⟩ hab
    by_cases hacrit : criticalIndex ≤ a
    · exact h ⟨hacrit, ha.2⟩ ⟨hacrit.trans hab.le, hb.2⟩ hab
    exact lt_trans (counterexampleExcess_neg_above hb (lt_of_not_ge hbcrit))
      (counterexampleExcess_pos_below ha (lt_of_not_ge hacrit))

/-- Continuity, the unique zero, and strict order up to that zero are proved;
only strict decrease above the zero remains in Proposition 3. -/
theorem proposition3_iff_strictAnti_after_critical : Proposition3Statement ↔
    StrictAntiOn counterexampleExcess (Set.Icc criticalIndex 2) :=
  proposition3_iff_strictAnti.trans counterexampleExcess_strictAnti_iff_after_critical

end BinaryPair
