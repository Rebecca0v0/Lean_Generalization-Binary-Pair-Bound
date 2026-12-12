import BinaryPair.Conjecture
import BinaryPair.Continuity
import Mathlib.Topology.Order.Monotone

/-!
# Admissible inner indices in equation (24)

For a fixed outer index, the admissible part of [1/2,2] is closed and
downward closed within that interval. Hence the supremum is attained
whenever the section is nonempty. The proof only needs parameter continuity
of Φ at a fixed probability, even though (24) involves a varying inverse.
-/

namespace BinaryPair

/-- The sharp profile based on the KL coefficient works exactly for indices
at least one in the manuscript's range. -/
theorem admissible_two_iff {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    Admissible a 2 ↔ 1 ≤ a := by
  constructor
  · exact fun h => le_of_not_gt fun hlt => conjecture1 a ⟨ha.1, hlt⟩ h
  · exact fun h => corollary2 ⟨h, ha.2⟩ (by norm_num)

/-- Decreasing the inner index weakens the required inequality. -/
theorem Admissible.mono_inner {a b c : ℝ} (h : Admissible a c) (ha : 0 < a)
    (hb : 1 / 2 ≤ b) (hbc : b ≤ c) (hc : c ≤ 2) : Admissible a b := by
  intro B
  have ht := Guo.sstar_mem B
  exact (h B).trans (phi_antitone ha
    (ChenNair.inv_mem (by linarith : 0 < b) ht)
    (ChenNair.inv_mem (by linarith : 0 < c) ht)
    (phiInv_parameter_mono hb hbc hc ht))

/-- The nonnegative part keeps the inverse in its domain without any
extra assumption about the sign of the posterior entropy. -/
private lemma clipped_entropy_mem (B : Pair) {a : ℝ} (ha : 0 < a) :
    max 0 (B.entropy (phi a)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hu := ChenNair.phi_mem ha B.u_mem
  have hv := ChenNair.phi_mem ha B.v_mem
  have hm := unitInterval_mix B.q_mem hu hv
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  exact sub_le_of_le_add (hm.2.trans (le_add_of_nonneg_right (ChenNair.phi_mem ha B.hs).1))

/-- Move the inverse to the fixed outer index. -/
private lemma bound_iff_fixed_argument (B : Pair) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    B.entropy (phi a) ≤ phi a (phiInv b B.sstar) ↔
      phi b (phiInv a (max 0 (B.entropy (phi a)))) ≤ B.sstar := by
  have ht := Guo.sstar_mem B
  have he := clipped_entropy_mem B ha
  have hp := ChenNair.inv_mem ha he
  have hq := ChenNair.inv_mem hb ht
  have hn := (ChenNair.phi_mem ha
    (show phiInv b B.sstar ∈ Set.Icc 0 1 from ⟨hq.1, by linarith [hq.2]⟩)).1
  have h := ((ChenNair.phi_strictAnti ha).le_iff_le hp hq).trans
    ((ChenNair.phi_strictAnti hb).le_iff_le hp hq).symm
  rwa [ChenNair.right_inverse ha he, ChenNair.right_inverse hb ht,
    max_le_iff, and_iff_right hn] at h

def admissibleIndices (a : ℝ) : Set ℝ :=
  {b ∈ Set.Icc (1 / 2) 2 | Admissible a b}

/-- The threshold βc on the paper's parameter interval. In the empty case
Lean's real supremum is zero, below all candidate indices. -/
noncomputable def criticalBeta (a : ℝ) : ℝ := sSup (admissibleIndices a)

lemma admissibleIndices_bddAbove (a : ℝ) : BddAbove (admissibleIndices a) :=
  ⟨2, fun _ hb => hb.1.2⟩

theorem admissibleIndices_closed {a : ℝ} (ha : 0 < a) :
    IsClosed (admissibleIndices a) := by
  apply isClosed_of_closure_subset
  intro b hb
  have hm : b ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    closure_minimal (fun _ hx => hx.1) isClosed_Icc hb
  refine ⟨hm, fun B => ?_⟩
  apply (bound_iff_fixed_argument B ha (by linarith [hm.1] : 0 < b)).mpr
  have hp := ChenNair.inv_mem ha (clipped_entropy_mem B ha)
  have hc := phi_continuousAt_parameter (by linarith [hm.1] : 0 < b)
    (show phiInv a (max 0 (B.entropy (phi a))) ∈ Set.Icc 0 1 from
      ⟨hp.1, by linarith [hp.2]⟩)
  apply ContinuousWithinAt.closure_le hb hc.continuousWithinAt continuousWithinAt_const
  exact fun c h => (bound_iff_fixed_argument B ha (by linarith [h.1.1] : 0 < c)).mp (h.2 B)

/-- Every nonempty section has a largest admissible index. -/
theorem criticalBeta_isGreatest {a : ℝ} (ha : 0 < a)
    (h : (admissibleIndices a).Nonempty) :
    IsGreatest (admissibleIndices a) (criticalBeta a) :=
  (admissibleIndices_closed ha).isGreatest_csSup h (admissibleIndices_bddAbove a)

theorem admissible_iff_le_criticalBeta {a b : ℝ} (ha : 0 < a)
    (hb : b ∈ Set.Icc (1 / 2) 2) : Admissible a b ↔ b ≤ criticalBeta a := by
  constructor
  · exact fun h => le_csSup (admissibleIndices_bddAbove a) ⟨hb, h⟩
  · intro h
    rcases (admissibleIndices a).eq_empty_or_nonempty with he | hn
    · rw [criticalBeta, he, Real.sSup_empty] at h
      linarith [hb.1]
    · have hm := (criticalBeta_isGreatest ha hn).1
      exact hm.2.mono_inner ha hb.1 h hm.1.2

theorem criticalBeta_le_two (a : ℝ) : criticalBeta a ≤ 2 :=
  Real.sSup_le (fun _ h => h.1.2) (by norm_num)

/-- The transfer theorem makes the optimal inner index nondecreasing. -/
theorem criticalBeta_mono : MonotoneOn criticalBeta (Set.Icc (1 / 2) 2) := by
  intro a ha b hb hab
  have hb0 : 0 < b := by linarith [hb.1]
  apply Real.sSup_le
  · intro c hc
    exact (admissible_iff_le_criticalBeta hb0 hc.1).mp
      (theorem3 ha.1 hab hb.2 hc.1 hc.2)
  · exact Real.sSup_nonneg (fun _ h => by linarith [h.1.1])

/-- The top value is attained precisely on the Shannon and super-Shannon side. -/
theorem criticalBeta_eq_two_iff {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    criticalBeta a = 2 ↔ 1 ≤ a := by
  rw [← admissible_two_iff ha, admissible_iff_le_criticalBeta
    (by linarith [ha.1] : 0 < a) (by norm_num)]
  exact ⟨fun h => h.ge, fun h => le_antisymm (criticalBeta_le_two a) h⟩

theorem criticalBeta_lt_two {a : ℝ} (ha : a ∈ Set.Ico (1 / 2) 1) :
    criticalBeta a < 2 :=
  lt_of_le_of_ne (criticalBeta_le_two a) (fun he =>
    ha.2.not_ge ((criticalBeta_eq_two_iff ⟨ha.1, by linarith [ha.2]⟩).mp he))

end BinaryPair
