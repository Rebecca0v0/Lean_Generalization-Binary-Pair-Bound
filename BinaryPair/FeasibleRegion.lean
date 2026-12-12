import BinaryPair.HellingerKL
import BinaryPair.OuterContinuity

/-!
# Closed sections of the admissible region in equation (24)

Hellinger admissibility supplies a common lower endpoint for every section.
The supremum is therefore always attained in the paper's parameter range.
-/

namespace BinaryPair

/-- A single inner index works uniformly in the outer parameter. -/
theorem admissible_half {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    Admissible a (1 / 2) :=
  theorem3 le_rfl ha.1 ha.2 (by norm_num) admissible_half_half

theorem admissibleIndices_nonempty {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    (admissibleIndices a).Nonempty :=
  ⟨1 / 2, by norm_num, admissible_half ha⟩

/-- No nonemptiness premise is needed on the manuscript's entire interval. -/
theorem criticalBeta_maximum {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    IsGreatest (admissibleIndices a) (criticalBeta a) :=
  criticalBeta_isGreatest (by linarith [ha.1]) (admissibleIndices_nonempty ha)

theorem criticalBeta_mem {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    criticalBeta a ∈ Set.Icc (1 / 2) 2 :=
  (criticalBeta_maximum ha).1.1

/-- All inner indices from the Hellinger endpoint up to the optimum work. -/
theorem admissibleIndices_eq_Icc {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    admissibleIndices a = Set.Icc (1 / 2) (criticalBeta a) := by
  ext b
  constructor
  · intro hb
    exact ⟨hb.1.1, (criticalBeta_maximum ha).2 hb⟩
  · intro hb
    have hm : b ∈ Set.Icc (1 / 2) 2 := ⟨hb.1, hb.2.trans (criticalBeta_le_two a)⟩
    exact ⟨hm, (admissible_iff_le_criticalBeta (by linarith [ha.1]) hm).mpr hb.2⟩

theorem criticalBeta_mem_below_one {a : ℝ} (ha : a ∈ Set.Ico (1 / 2) 1) :
    criticalBeta a ∈ Set.Ico (1 / 2) 2 :=
  ⟨(criticalBeta_mem ⟨ha.1, by linarith [ha.2]⟩).1, criticalBeta_lt_two ha⟩

open Filter Topology

/-- A single pair suffices uniformly up to any fixed outer index below one.
The neighborhood of the top inner index is also uniform in the outer index. -/
theorem exists_uniform_violation {a : ℝ} (ha : a ∈ Set.Ico (1 / 2) 1) :
    ∃ B : Pair, ∀ᶠ b : ℝ in 𝓝 2, ∀ c ∈ Set.Icc (1 / 2) a,
      phi c (phiInv b B.sstar) < B.entropy (phi c) := by
  obtain ⟨B, hB⟩ := exists_pair_violating_near_two ha
  refine ⟨B, ?_⟩
  filter_upwards [hB, Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with b hv hb
  intro c hc
  have hp := ChenNair.inv_mem hb (sstar_mem_formula B)
  exact lt_of_not_ge fun h => (not_le_of_gt hv) (entropy_transfer B hc.1 hc.2
    (by linarith [ha.2]) ⟨hp.1, by linarith [hp.2]⟩ h)

/-- The set of parameter pairs in the paper for which (24) holds universally. -/
def admissibleRegion : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Set.Icc (1 / 2) 2 ∧ z.2 ∈ admissibleIndices z.1}

/-- At a non-admissible point, separate the inner index from the optimum
by a horizontal line. The closed outer section on this line excludes a
neighborhood, so the entire region is closed. -/
theorem admissibleRegion_closed : IsClosed admissibleRegion := by
  apply isClosed_of_closure_subset
  intro z hz
  have box : z ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2 :=
    closure_minimal (show admissibleRegion ⊆
      Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2 from fun _ h => ⟨h.1, h.2.1⟩)
      (isClosed_Icc.prod isClosed_Icc) hz
  refine ⟨box.1, box.2, ?_⟩
  have ha : 0 < z.1 := by linarith [box.1.1]
  apply (admissible_iff_le_criticalBeta ha box.2).mpr
  apply le_of_not_gt
  intro hlt
  obtain ⟨t, ht, hb⟩ := exists_between hlt
  have htm : t ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨(criticalBeta_mem box.1).1.trans ht.le, hb.le.trans box.2.2⟩
  have hnot : z.1 ∉ admissibleOuterIndices t :=
    fun h => (not_le_of_gt ht) ((admissible_iff_le_criticalBeta ha htm).mp h.2)
  have h₁ : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.1 ∉ admissibleOuterIndices t :=
    continuousAt_fst.preimage_mem_nhds
      ((admissibleOuterIndices_closed htm).isOpen_compl.mem_nhds hnot)
  have h₂ : ∀ᶠ w : ℝ × ℝ in 𝓝 z, t < w.2 :=
    continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds hb)
  obtain ⟨w, hw, hn, htw⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually (h₁.and h₂)).exists
  exact hn ⟨hw.1, hw.2.2.mono_inner (by linarith [hw.1.1]) htm.1 htw.le hw.2.1.2⟩

theorem admissibleRegion_compact : IsCompact admissibleRegion :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset admissibleRegion_closed
    (show admissibleRegion ⊆ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2 from
      fun _ h => ⟨h.1, h.2.1⟩)

end BinaryPair
