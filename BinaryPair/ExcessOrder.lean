import BinaryPair.OpenStatements

/-!
# Order of the normalized counterexample excess

The new paper asserts strict decrease of the *unnormalized* excess. This file
proves a different, unconditional consequence of Chen--Nair concavity: the
excess divided by its positive posterior entropy factor is nonincreasing.
This does not silently assume Proposition 3 or upgrade weak order to strict order.
-/
namespace BinaryPair

namespace TransferMap

/-- The chord joining `(x,F x)` to `(1,1)` controls complementary ratios. -/
theorem complement_ratio_le {F : ℝ → ℝ} (hF : TransferMap F)
    {x y : ℝ} (hx : UnitInterval x) (hy : UnitInterval y)
    (hxy : x ≤ y) (hx1 : x < 1) :
    (1 - F y) / (1 - F x) ≤ (1 - y) / (1 - x) := by
  have hd : 0 < 1 - x := sub_pos.mpr hx1
  have hdF : 0 < 1 - F x := by
    have h := hF.strictMono hx
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hx1
    rw [hF.one] at h
    linarith
  have hw : 0 ≤ (1 - y) / (1 - x) :=
    div_nonneg (sub_nonneg.mpr hy.2) hd.le
  have hz : 0 ≤ (y - x) / (1 - x) := div_nonneg (sub_nonneg.mpr hxy) hd.le
  have hs : (1 - y) / (1 - x) + (y - x) / (1 - x) = 1 := by
    field_simp [ne_of_gt hd]
    <;> ring
  have hm : (1 - y) / (1 - x) * x + (y - x) / (1 - x) * 1 = y := by
    field_simp [ne_of_gt hd]
    <;> ring
  have hj := hF.concave.2 hx (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    hw hz hs
  simp only [smul_eq_mul] at hj
  rw [hm, hF.one] at hj
  simp only [mul_one] at hj
  have hscaled := mul_le_mul_of_nonneg_left hj hd.le
  have hmul : (1 - x) * ((1 - y) / (1 - x) * F x + (y - x) / (1 - x)) =
      (1 - y) * F x + (y - x) := by
    field_simp [ne_of_gt hd]
    <;> ring
  rw [hmul] at hscaled
  apply (div_le_div_iff₀ hdF hd).mpr
  nlinarith

end TransferMap

/-- The complementary entropy ratio that determines the sign of the excess. -/
noncomputable def complementRatio (a p r : ℝ) : ℝ :=
  (1 - phi a p) / (1 - phi a r)

lemma phi_lt_one {a r : ℝ} (ha : 0 < a) (hr : r ∈ Set.Ioc 0 (1 / 2)) :
    phi a r < 1 := by
  have h := ChenNair.phi_strictAnti ha
    (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num) ⟨hr.1.le, hr.2⟩ hr.1
  rwa [ChenNair.phi_zero ha] at h

/-- A normalized ratio is ordered by the family parameter. No strictness of
parameter dependence is needed or asserted. -/
theorem complementRatio_parameter_antitone {a b p r : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hp : 0 ≤ p) (hpr : p ≤ r) (hr : r ∈ Set.Ioc 0 (1 / 2)) :
    complementRatio b p r ≤ complementRatio a p r := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpbranch : p ∈ Set.Icc 0 (1 / 2) := ⟨hp, hpr.trans hr.2⟩
  have hrbranch : r ∈ Set.Icc 0 (1 / 2) := ⟨hr.1.le, hr.2⟩
  have hpmem : p ∈ Set.Icc 0 1 := ⟨hp, by linarith [hpbranch.2]⟩
  have hrmem : r ∈ Set.Icc 0 1 := ⟨hr.1.le, by linarith [hr.2]⟩
  have h := (extended_transfer ha hab hb).complement_ratio_le
    (ChenNair.phi_mem ha0 hrmem) (ChenNair.phi_mem ha0 hpmem)
    (phi_antitone ha0 hpbranch hrbranch hpr) (phi_lt_one ha0 hr)
  rw [transport_phi ha0 hb0 hpmem, transport_phi ha0 hb0 hrmem] at h
  exact h

/-- The posterior value below one half for the fixed Z-channel. -/
noncomputable def counterexampleR : ℝ := 1 - 1 / Real.sqrt 2

noncomputable def counterexampleP : ℝ := counterexampleR / 2

lemma counterexampleR_mem : counterexampleR ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hspos : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hsmall : (1 / 2 : ℝ) < 1 / Real.sqrt (2 : ℝ) := by
    apply (lt_div_iff₀ hspos).mpr
    linarith [sqrt_two_bounds.2]
  have hlarge : 1 / Real.sqrt (2 : ℝ) < 1 := by
    apply (div_lt_one hspos).mpr
    exact sqrt_two_bounds.1
  unfold counterexampleR
  constructor <;> linarith

lemma counterexampleP_mem : counterexampleP ∈ Set.Ioo (0 : ℝ) counterexampleR := by
  unfold counterexampleP
  constructor <;> linarith [counterexampleR_mem.1]

/-- For this particular channel, the full excess reduces to two complementary
entropies, at fixed spatial arguments independent of the index. -/
theorem counterexampleExcess_complement {a : ℝ} (ha : 0 < a) :
    counterexampleExcess a =
      (1 - phi a counterexampleP) -
        (1 / Real.sqrt 2) * (1 - phi a counterexampleR) := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hq : counterexample.s / counterexample.q = 1 / Real.sqrt (2 : ℝ) := by
    rw [counterexample_q]
    change (1 / 2 : ℝ) / (1 / Real.sqrt 2) = 1 / Real.sqrt 2
    field_simp [hs]
    nlinarith
  have hqmem : (1 / Real.sqrt (2 : ℝ)) ∈ Set.Icc 0 1 := by
    rw [← counterexample_q]
    exact counterexample.q_mem
  have hsym : phi a (1 / Real.sqrt (2 : ℝ)) = phi a counterexampleR := by
    exact (ChenNair.phi_symm ha hqmem).symm
  have hp : (1 - Real.sqrt (1 / 2 : ℝ)) / 2 = counterexampleP := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]
    rfl
  unfold counterexampleExcess
  rw [z_channel_entropy counterexample ha rfl, hq, counterexample_q, hsym]
  have hhalf : phi a counterexample.s = 0 := ChenNair.phi_half ha
  rw [hhalf]
  unfold profile
  rw [hp]
  ring

/-- A strictly positive normalization factor on the entire parameter range. -/
theorem counterexample_factor_pos {a : ℝ} (ha : 0 < a) :
    0 < 1 - phi a counterexampleR :=
  sub_pos.mpr (phi_lt_one ha ⟨counterexampleR_mem.1, counterexampleR_mem.2.le⟩)

noncomputable def normalizedCounterexampleExcess (a : ℝ) : ℝ :=
  counterexampleExcess a / (1 - phi a counterexampleR)

theorem normalizedCounterexampleExcess_eq {a : ℝ} (ha : 0 < a) :
    normalizedCounterexampleExcess a =
      complementRatio a counterexampleP counterexampleR - 1 / Real.sqrt 2 := by
  unfold normalizedCounterexampleExcess complementRatio
  rw [counterexampleExcess_complement ha]
  rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt (counterexample_factor_pos ha))]

/-- A consequence of the trusted composition theorem: normalized excess is
antitone. This is not the strict anti-monotonicity assertion in Proposition 3. -/
theorem normalizedCounterexampleExcess_antitone :
    AntitoneOn normalizedCounterexampleExcess (Set.Icc (1 / 2) 2) := by
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  rw [normalizedCounterexampleExcess_eq ha0, normalizedCounterexampleExcess_eq hb0]
  exact sub_le_sub_right (complementRatio_parameter_antitone ha.1 hab hb.2
    counterexampleP_mem.1.le counterexampleP_mem.2.le
    ⟨counterexampleR_mem.1, counterexampleR_mem.2.le⟩) _

/-- Dividing by the positive factor preserves every strict sign assertion. -/
theorem normalizedCounterexampleExcess_pos_iff {a : ℝ} (ha : 0 < a) :
    0 < normalizedCounterexampleExcess a ↔ 0 < counterexampleExcess a := by
  unfold normalizedCounterexampleExcess
  rw [lt_div_iff₀ (counterexample_factor_pos ha), zero_mul]

/-- The non-strict sign is also preserved. -/
theorem normalizedCounterexampleExcess_nonpos_iff {a : ℝ} (ha : 0 < a) :
    normalizedCounterexampleExcess a ≤ 0 ↔ counterexampleExcess a ≤ 0 := by
  unfold normalizedCounterexampleExcess
  rw [div_le_iff₀ (counterexample_factor_pos ha), zero_mul]


/-- The normalization neither creates nor removes a zero. -/
theorem normalizedCounterexampleExcess_eq_zero_iff {a : ℝ} (ha : 0 < a) :
    normalizedCounterexampleExcess a = 0 ↔ counterexampleExcess a = 0 := by
  unfold normalizedCounterexampleExcess
  constructor
  · intro h
    have he := (div_eq_iff (ne_of_gt (counterexample_factor_pos ha))).mp h
    simpa only [zero_mul] using he
  · intro h
    rw [h, zero_div]

/-- Any two zeros force the whole intervening interval to vanish. Together
with a separate analyticity argument, this can rule out multiple roots. -/
theorem counterexampleExcess_zero_between {a b t : ℝ}
    (ha : a ∈ Set.Icc (1 / 2) 2) (hb : b ∈ Set.Icc (1 / 2) 2)
    (hat : a ≤ t) (htb : t ≤ b)
    (hEa : counterexampleExcess a = 0) (hEb : counterexampleExcess b = 0) :
    counterexampleExcess t = 0 := by
  have ht : t ∈ Set.Icc (1 / 2) 2 := ⟨ha.1.trans hat, htb.trans hb.2⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have hNa := (normalizedCounterexampleExcess_eq_zero_iff ha0).mpr hEa
  have hNb := (normalizedCounterexampleExcess_eq_zero_iff hb0).mpr hEb
  have hlo := normalizedCounterexampleExcess_antitone ht hb htb
  have hhi := normalizedCounterexampleExcess_antitone ha ht hat
  apply (normalizedCounterexampleExcess_eq_zero_iff ht0).mp
  linarith

end BinaryPair
