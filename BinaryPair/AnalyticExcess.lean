import BinaryPair.Continuity
import BinaryPair.ExcessOrder

/-!
# An exact unique crossing

Analyticity rules out a nontrivial interval of zeros. Together with the
order of the normalized excess, it proves uniqueness of the crossing without
assuming strict monotonicity of the unnormalized excess.
-/
namespace BinaryPair
open Filter Topology

/-- The explicit family is analytic in the positive parameter away from one.
No extra analytic premise is imported for this statement. -/
theorem phi_analyticAt_parameter_ne_one {a p : ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hp : p ∈ Set.Icc 0 1) :
    AnalyticAt ℝ (fun b : ℝ => phi b p) a := by
  by_cases hp0 : p = 0
  · subst p
    apply (analyticAt_const (v := (1 : ℝ))).congr
    filter_upwards [Ioi_mem_nhds ha] with b hb
    exact (ChenNair.phi_zero hb).symm
  by_cases hp1 : p = 1
  · subst p
    apply (analyticAt_const (v := (1 : ℝ))).congr
    filter_upwards [Ioi_mem_nhds ha] with b hb
    have h := ChenNair.phi_symm hb (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    simpa only [sub_zero, ChenNair.phi_zero hb] using h.symm
  have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
  have hp'_pos : 0 < 1 - p := by
    have hlt : p < 1 := lt_of_le_of_ne hp.2 hp1
    linarith
  have hp_an : AnalyticAt ℝ (fun b : ℝ => Real.rpow p b) a := by
    have h : AnalyticAt ℝ (fun b : ℝ => Real.exp (Real.log p * b)) a :=
      ((analyticAt_const (v := Real.log p)).mul analyticAt_id).rexp
    simpa only [Real.rpow_def_of_pos hp_pos] using h
  have hp'_an : AnalyticAt ℝ (fun b : ℝ => Real.rpow (1 - p) b) a := by
    have h : AnalyticAt ℝ (fun b : ℝ => Real.exp (Real.log (1 - p) * b)) a :=
      ((analyticAt_const (v := Real.log (1 - p))).mul analyticAt_id).rexp
    simpa only [Real.rpow_def_of_pos hp'_pos] using h
  have hsum_pos : 0 < Real.rpow p a + Real.rpow (1 - p) a :=
    add_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hp'_pos _)
  have hexponent : AnalyticAt ℝ
      (fun b : ℝ => (Real.log b / Real.log 2) / (b - 1)) a :=
    ((analyticAt_log ha).fun_div analyticAt_const
      (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).fun_div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ha1)
  have hpower : AnalyticAt ℝ
      (fun b : ℝ => Real.rpow (Real.rpow p b + Real.rpow (1 - p) b)
        ((Real.log b / Real.log 2) / (b - 1))) a := by
    have he := (((hp_an.add hp'_an).log hsum_pos).mul hexponent).rexp
    apply he.congr
    filter_upwards with b
    rw [Real.rpow_def_of_pos
      (add_pos (Real.rpow_pos_of_pos hp_pos b) (Real.rpow_pos_of_pos hp'_pos b))]
  have hformula : AnalyticAt ℝ
      (fun b : ℝ => 1 - b / (1 - b) *
        (Real.rpow (Real.rpow p b + Real.rpow (1 - p) b)
          ((Real.log b / Real.log 2) / (b - 1)) - 1)) a :=
    analyticAt_const.sub
      ((analyticAt_id.fun_div (analyticAt_const.sub analyticAt_id)
        (by intro h; apply ha1; linarith)).mul (hpower.sub analyticAt_const))
  apply hformula.congr
  filter_upwards [isOpen_ne.mem_nhds ha1] with b hb
  simp only [phi, if_neg hb]

/-- On (0,1), the excess is analytic. The removable point at one is unnecessary
for the identity theorem, because every possible zero lies below one. -/
theorem counterexampleExcess_analyticOn :
    AnalyticOnNhd ℝ counterexampleExcess (Set.Ioo 0 1) := by
  intro a ha
  have ha1 : a ≠ 1 := ne_of_lt ha.2
  have hu := phi_analyticAt_parameter_ne_one ha.1 ha1 counterexample.u_mem
  have hv := phi_analyticAt_parameter_ne_one ha.1 ha1 counterexample.v_mem
  have hs := phi_analyticAt_parameter_ne_one ha.1 ha1 counterexample.hs
  have hp := profile_input_mem (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hb := phi_analyticAt_parameter_ne_one ha.1 ha1
    (show (1 - Real.sqrt (1 / 2 : ℝ)) / 2 ∈ Set.Icc 0 1 from
      ⟨hp.1, by linarith [hp.2]⟩)
  exact (((analyticAt_const.mul hu).add
    (analyticAt_const.mul hv)).sub hs).sub hb

/-- There cannot be an interval of zeros inside (0,1). -/
theorem counterexampleExcess_no_zero_interval {r s : ℝ}
    (hr : 0 < r) (hs : s < 1) (hrs : r < s)
    (hzero : ∀ a ∈ Set.Ioo r s, counterexampleExcess a = 0) : False := by
  have hmid : (r + s) / 2 ∈ Set.Ioo r s := by constructor <;> linarith
  have hmid01 : (r + s) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith
  have he : counterexampleExcess =ᶠ[𝓝 ((r + s) / 2)] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with a ha
    exact hzero a ha
  have hall := counterexampleExcess_analyticOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Ioo hmid01 he
  have hz : counterexampleExcess (1 / 2) = 0 :=
    hall (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  linarith [counterexampleExcess_half_pos]

/-- Every zero in the manuscript's parameter range lies below one. -/
lemma counterexampleExcess_zero_lt_one {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 2) 2) (hea : counterexampleExcess a = 0) : a < 1 := by
  by_contra h
  have hneg := counterexampleExcess_neg_of_one_le ⟨le_of_not_gt h, ha.2⟩
  rw [hea] at hneg
  exact (lt_irrefl (0 : ℝ)) hneg

/-- The unique-zero conclusion of Proposition 3. The proof uses analyticity and
the normalized order, and does not assume strict decrease of the raw excess. -/
theorem counterexampleExcess_unique_zero {a b : ℝ}
    (ha : a ∈ Set.Icc (1 / 2) 2) (hb : b ∈ Set.Icc (1 / 2) 2)
    (hea : counterexampleExcess a = 0) (heb : counterexampleExcess b = 0) : a = b := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have ha1 := counterexampleExcess_zero_lt_one ha hea
  have hb1 := counterexampleExcess_zero_lt_one hb heb
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (counterexampleExcess_no_zero_interval ha0 hb1 hlt
      (fun t ht => counterexampleExcess_zero_between ha hb ht.1.le ht.2.le hea heb))
  · exact heq
  · exact False.elim (counterexampleExcess_no_zero_interval hb0 ha1 hgt
      (fun t ht => counterexampleExcess_zero_between hb ha ht.1.le ht.2.le heb hea))

/-- Existence and uniqueness on the entire stated interval. The decimal
location and strict decrease of the raw excess remain separate claims. -/
theorem counterexampleExcess_existsUnique_zero :
    ∃! a : ℝ, a ∈ Set.Icc (1 / 2) 2 ∧ counterexampleExcess a = 0 := by
  obtain ⟨a, ha, hea⟩ := counterexampleExcess_exists_zero
  have ha' : a ∈ Set.Icc (1 / 2) 2 := ⟨ha.1.le, by linarith [ha.2]⟩
  refine ⟨a, ⟨ha', hea⟩, ?_⟩
  intro b hb
  exact counterexampleExcess_unique_zero hb.1 ha' hb.2 hea

end BinaryPair
