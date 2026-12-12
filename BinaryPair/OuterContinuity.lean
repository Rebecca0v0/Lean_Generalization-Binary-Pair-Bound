import BinaryPair.Admissibility
import Mathlib.Topology.Semicontinuous

/-!
# Dependence of the optimal inner index on the outer index

Fixing the inner index fixes the probability on the right of (24).
Continuity in the outer index then gives closed sections, which describe
the superlevel sets of the optimal inner index.
-/

namespace BinaryPair
open Filter Topology

def admissibleOuterIndices (b : ℝ) : Set ℝ :=
  {a ∈ Set.Icc (1 / 2) 2 | Admissible a b}

/-- For a fixed inner index every limiting outer index in the paper's
parameter interval preserves the universal inequality. -/
theorem admissibleOuterIndices_closed {b : ℝ} (hb : b ∈ Set.Icc (1 / 2) 2) :
    IsClosed (admissibleOuterIndices b) := by
  apply isClosed_of_closure_subset
  intro a ha
  have hm : a ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    closure_minimal (fun _ h => h.1) isClosed_Icc ha
  have ha0 : 0 < a := by linarith [hm.1]
  refine ⟨hm, fun B => ?_⟩
  have hp := ChenNair.inv_mem (by linarith [hb.1] : 0 < b) (Guo.sstar_mem B)
  have hl : ContinuousAt (fun x => B.entropy (phi x)) a :=
    ((continuousAt_const.mul (phi_continuousAt_parameter ha0 B.u_mem)).add
      (continuousAt_const.mul (phi_continuousAt_parameter ha0 B.v_mem))).sub
        (phi_continuousAt_parameter ha0 B.hs)
  have hr := phi_continuousAt_parameter ha0
    (show phiInv b B.sstar ∈ Set.Icc 0 1 from ⟨hp.1, by linarith [hp.2]⟩)
  exact ContinuousWithinAt.closure_le ha hl.continuousWithinAt hr.continuousWithinAt
    (fun _ h => h.2 B)

/-- Each outer section contains the Shannon index. Its least element
therefore exists, and the transfer theorem fills the interval above it. -/
theorem admissibleOuterIndices_eq_Icc {b : ℝ} (hb : b ∈ Set.Icc (1 / 2) 2) :
    admissibleOuterIndices b = Set.Icc (sInf (admissibleOuterIndices b)) 2 := by
  have hn : (admissibleOuterIndices b).Nonempty :=
    ⟨1, by norm_num, corollary2 (by norm_num) hb⟩
  have hl : BddBelow (admissibleOuterIndices b) := ⟨1 / 2, fun _ h => h.1.1⟩
  have hm := (admissibleOuterIndices_closed hb).isLeast_csInf hn hl
  ext a
  constructor
  · exact fun h => ⟨hm.2 h, h.1.2⟩
  · intro h
    exact ⟨⟨hm.1.1.1.trans h.1, h.2⟩, theorem3 hm.1.1.1 h.1 h.2 hb hm.1.2⟩

/-- A positive superlevel discards empty sections, whose real supremum
is zero. For levels below 1/2 the first possible admissible index is 1/2. -/
theorem criticalBeta_superlevel_closed (t : ℝ) :
    IsClosed {a ∈ Set.Icc (1 / 2 : ℝ) 2 | t ≤ criticalBeta a} := by
  rcases le_or_gt t 0 with ht | ht
  · have h (a : ℝ) : t ≤ criticalBeta a :=
      ht.trans (Real.sSup_nonneg (fun _ hb => by linarith [hb.1.1]))
    simpa only [h, and_true, Set.setOf_mem_eq] using
      (isClosed_Icc : IsClosed (Set.Icc (1 / 2 : ℝ) 2))
  rcases le_or_gt t 2 with ht2 | ht2
  · have hb : max (1 / 2 : ℝ) t ∈ Set.Icc (1 / 2) 2 :=
      ⟨le_max_left _ _, max_le (by norm_num) ht2⟩
    convert admissibleOuterIndices_closed hb using 1
    ext a
    simp only [admissibleOuterIndices, Set.mem_setOf_eq]
    refine and_congr_right fun ha => ?_
    have ha0 : 0 < a := by linarith [ha.1]
    rw [admissible_iff_le_criticalBeta ha0 hb, max_le_iff]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    rcases (admissibleIndices a).eq_empty_or_nonempty with he | hn
    · rw [criticalBeta, he, Real.sSup_empty] at h
      exact (not_le_of_gt ht h).elim
    · exact (criticalBeta_isGreatest ha0 hn).1.1.1
  · have h (a : ℝ) : ¬ t ≤ criticalBeta a :=
      not_le_of_gt (lt_of_le_of_lt (criticalBeta_le_two a) ht2)
    simp [h]

theorem criticalBeta_upperSemicontinuousOn :
    UpperSemicontinuousOn criticalBeta (Set.Icc (1 / 2) 2) := by
  intro a _ t ht
  have h : a ∉ {x ∈ Set.Icc (1 / 2 : ℝ) 2 | t ≤ criticalBeta x} :=
    fun hx => not_le_of_gt ht hx.2
  have hn := (criticalBeta_superlevel_closed t).isOpen_compl.mem_nhds h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with x hx hnot
  exact lt_of_not_ge fun hle => hnot ⟨hx, hle⟩

/-- Right continuity relative to the parameter interval, including its
endpoints. Monotonicity supplies the lower bound on the right. -/
theorem criticalBeta_continuousWithinAt_right {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    ContinuousWithinAt criticalBeta (Set.Icc a 2) a := by
  have hsub : Set.Icc a 2 ⊆ Set.Icc (1 / 2 : ℝ) 2 :=
    fun _ hx => ⟨ha.1.trans hx.1, hx.2⟩
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
    ⟨?_, (criticalBeta_upperSemicontinuousOn a ha).mono hsub⟩
  intro t ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ht.trans_le (criticalBeta_mono ha (hsub hx) hx.1)

end BinaryPair
