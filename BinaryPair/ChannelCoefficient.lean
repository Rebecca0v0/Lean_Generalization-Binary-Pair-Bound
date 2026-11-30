import BinaryPair.Endpoints

/-!
# Local channel coefficient and the distinguished input

Algebraic proofs of the local maximal-correlation bound from §VI-A. No
information-theoretic assumption is added here. The local coefficient must not
be confused with the distribution-dependent KL coefficient `sstar`.
-/
namespace BinaryPair
namespace Pair
noncomputable section

def rowRoot0 (B : Pair) : ℝ := Real.sqrt (B.c * (1 - B.c))
def rowRoot1 (B : Pair) : ℝ := Real.sqrt (B.d * (1 - B.d))
def distinguishedInput (B : Pair) : ℝ := B.rowRoot0 / (B.rowRoot0 + B.rowRoot1)
def localCoefficient (B : Pair) : ℝ := B.k ^ 2 * B.s * (1 - B.s) / (B.q * (1 - B.q))

def withInput (B : Pair) (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Pair :=
  ⟨t, B.c, B.d, ht, B.hc, B.hd⟩

lemma rowRoot0_nonneg (B : Pair) : 0 ≤ B.rowRoot0 := Real.sqrt_nonneg _
lemma rowRoot1_nonneg (B : Pair) : 0 ≤ B.rowRoot1 := Real.sqrt_nonneg _

lemma rowRoot0_sq (B : Pair) : B.rowRoot0 ^ 2 = B.c * (1 - B.c) :=
  Real.sq_sqrt (mul_nonneg B.hc.1 (sub_nonneg.mpr B.hc.2))
lemma rowRoot1_sq (B : Pair) : B.rowRoot1 ^ 2 = B.d * (1 - B.d) :=
  Real.sq_sqrt (mul_nonneg B.hd.1 (sub_nonneg.mpr B.hd.2))

/-- A useful factorization of the channel-wide coefficient. -/
lemma eta_factorization (B : Pair) :
    B.eta * (B.k ^ 2 + (B.rowRoot0 + B.rowRoot1) ^ 2) = B.k ^ 2 := by
  let X := Real.sqrt ((1 - B.c) * (1 - B.d))
  let Y := Real.sqrt (B.c * B.d)
  have hx : X ^ 2 = (1 - B.c) * (1 - B.d) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr B.hc.2) (sub_nonneg.mpr B.hd.2))
  have hy : Y ^ 2 = B.c * B.d := Real.sq_sqrt (mul_nonneg B.hc.1 B.hd.1)
  have hcross : B.rowRoot0 * B.rowRoot1 = X * Y := by
    unfold rowRoot0 rowRoot1
    dsimp [X, Y]
    rw [← Real.sqrt_mul (mul_nonneg B.hc.1 (sub_nonneg.mpr B.hc.2)),
      ← Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr B.hc.2) (sub_nonneg.mpr B.hd.2))]
    congr 1
    ring
  have hsum : B.k ^ 2 + (B.rowRoot0 + B.rowRoot1) ^ 2 = (X + Y) ^ 2 := by
    have h0 := B.rowRoot0_sq
    have h1 := B.rowRoot1_sq
    unfold k
    nlinarith
  have hdiff : X ^ 2 - Y ^ 2 = B.k := by
    rw [hx, hy]
    unfold k
    ring
  change (X - Y) ^ 2 * (B.k ^ 2 + (B.rowRoot0 + B.rowRoot1) ^ 2) = B.k ^ 2
  rw [hsum]
  calc
    (X - Y) ^ 2 * (X + Y) ^ 2 = (X ^ 2 - Y ^ 2) ^ 2 := by ring
    _ = B.k ^ 2 := by rw [hdiff]

lemma output_variance_decomposition (B : Pair) :
    B.q * (1 - B.q) = B.k ^ 2 * B.s * (1 - B.s) +
      B.rowRoot0 ^ 2 * (1 - B.s) + B.rowRoot1 ^ 2 * B.s := by
  rw [B.rowRoot0_sq, B.rowRoot1_sq]
  unfold q k
  ring

/-- A square is the exact slack in the local coefficient bound. -/
lemma local_slack (B : Pair) :
    B.eta * (B.q * (1 - B.q)) - B.k ^ 2 * B.s * (1 - B.s) =
      B.eta * (B.rowRoot0 * (1 - B.s) - B.rowRoot1 * B.s) ^ 2 := by
  rw [B.output_variance_decomposition]
  have h := B.eta_factorization
  linear_combination B.s * (1 - B.s) * h

/-- The local coefficient is bounded by η, including null outputs. -/
theorem localCoefficient_le_eta (B : Pair) : B.localCoefficient ≤ B.eta := by
  by_cases hq : B.q * (1 - B.q) = 0
  · simp only [localCoefficient, hq, div_zero]
    exact B.eta_mem.1
  · have hd : 0 < B.q * (1 - B.q) := lt_of_le_of_ne
      (mul_nonneg B.q_mem.1 (sub_nonneg.mpr B.q_mem.2)) (Ne.symm hq)
    apply (div_le_iff₀ hd).mpr
    have h := B.local_slack
    have hn := mul_nonneg B.eta_mem.1
      (sq_nonneg (B.rowRoot0 * (1 - B.s) - B.rowRoot1 * B.s))
    linarith

/-- The equality characterization is stated with the needed nondegeneracy
conditions. Degenerate channels need not have a unique maximizing input. -/
theorem localCoefficient_eq_eta_iff (B : Pair)
    (hq : B.q ∈ Set.Ioo 0 1) (heta : 0 < B.eta)
    (hroots : 0 < B.rowRoot0 + B.rowRoot1) :
    B.localCoefficient = B.eta ↔ B.s = B.distinguishedInput := by
  have hden : B.q * (1 - B.q) ≠ 0 :=
    ne_of_gt (mul_pos hq.1 (sub_pos.mpr hq.2))
  have hrootne := ne_of_gt hroots
  have hslack := B.local_slack
  constructor
  · intro he
    have hnum : B.k ^ 2 * B.s * (1 - B.s) = B.eta * (B.q * (1 - B.q)) :=
      (div_eq_iff hden).mp he
    have hzero : B.rowRoot0 * (1 - B.s) - B.rowRoot1 * B.s = 0 := by
      have hmul : B.eta *
          (B.rowRoot0 * (1 - B.s) - B.rowRoot1 * B.s) ^ 2 = 0 := by
        linarith
      have hsq := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt heta)
      exact sq_eq_zero_iff.mp hsq
    apply (eq_div_iff hrootne).mpr
    nlinarith
  · intro hs
    have hprod : B.s * (B.rowRoot0 + B.rowRoot1) = B.rowRoot0 :=
      (eq_div_iff hrootne).mp hs
    have hzero : B.rowRoot0 * (1 - B.s) - B.rowRoot1 * B.s = 0 := by
      nlinarith
    apply (div_eq_iff hden).mpr
    rw [hzero] at hslack
    nlinarith

lemma distinguishedInput_mem (B : Pair)
    (hc : B.c ∈ Set.Ioo 0 1) (hd : B.d ∈ Set.Ioo 0 1) :
    B.distinguishedInput ∈ Set.Ioo 0 1 := by
  have h0 : 0 < B.rowRoot0 := Real.sqrt_pos.2 (mul_pos hc.1 (sub_pos.mpr hc.2))
  have h1 : 0 < B.rowRoot1 := Real.sqrt_pos.2 (mul_pos hd.1 (sub_pos.mpr hd.2))
  have hsum : 0 < B.rowRoot0 + B.rowRoot1 := add_pos h0 h1
  constructor
  · exact div_pos h0 hsum
  · exact (div_lt_one hsum).mpr (by linarith)

lemma q_interior (B : Pair) (hc : B.c ∈ Set.Ioo 0 1)
    (hd : B.d ∈ Set.Ioo 0 1) : B.q ∈ Set.Ioo 0 1 := by
  have hq := B.q_eq
  have hqc := B.one_sub_q_eq
  have hs0 := B.hs.1
  have hs1 := B.hs.2
  constructor
  · by_cases hs : B.s = 0
    · rw [hq, hs]
      simpa using hc.1
    · have hspos : 0 < B.s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hpos := mul_pos hspos (sub_pos.mpr hd.2)
      have hnonneg := mul_nonneg (sub_nonneg.mpr hs1) hc.1.le
      linarith
  · by_cases hs : B.s = 0
    · rw [hq, hs]
      simpa using hc.2
    · have hspos : 0 < B.s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hpos := mul_pos hspos hd.1
      have hnonneg := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hc.2.le)
      linarith

/-- The distinguished input attains the local upper bound on interior channels. -/
theorem distinguishedInput_attains (B : Pair)
    (hc : B.c ∈ Set.Ioo 0 1) (hd : B.d ∈ Set.Ioo 0 1) :
    (B.withInput B.distinguishedInput
      ⟨(B.distinguishedInput_mem hc hd).1.le,
       (B.distinguishedInput_mem hc hd).2.le⟩).localCoefficient = B.eta := by
  let ht := B.distinguishedInput_mem hc hd
  let C := B.withInput B.distinguishedInput ⟨ht.1.le, ht.2.le⟩
  have hroots : B.rowRoot0 + B.rowRoot1 ≠ 0 := by
    have h0 : 0 < B.rowRoot0 := Real.sqrt_pos.2 (mul_pos hc.1 (sub_pos.mpr hc.2))
    have h1 := B.rowRoot1_nonneg
    linarith
  have hcq := C.q_interior hc hd
  have hden : C.q * (1 - C.q) ≠ 0 := ne_of_gt (mul_pos hcq.1 (sub_pos.mpr hcq.2))
  have hs : C.s * (C.rowRoot0 + C.rowRoot1) = C.rowRoot0 := by
    change (B.rowRoot0 / (B.rowRoot0 + B.rowRoot1)) *
      (B.rowRoot0 + B.rowRoot1) = B.rowRoot0
    exact div_mul_cancel₀ _ hroots
  have hz : C.rowRoot0 * (1 - C.s) - C.rowRoot1 * C.s = 0 := by nlinarith
  have hslack := C.local_slack
  rw [hz] at hslack
  change C.localCoefficient = C.eta
  apply (div_eq_iff hden).mpr
  nlinarith


lemma eta_pos_of_k_ne_zero (B : Pair) (hk : B.k ≠ 0) : 0 < B.eta := by
  have hne : B.eta ≠ 0 := by
    intro hzero
    have h := B.eta_factorization
    rw [hzero, zero_mul] at h
    exact hk (sq_eq_zero_iff.mp h.symm)
  exact lt_of_le_of_ne B.eta_mem.1 (Ne.symm hne)

/-- A nonconstant interior channel has exactly one maximizing input for its
local coefficient. Constant channels are explicitly excluded. -/
theorem interior_localCoefficient_eq_eta_iff (B : Pair)
    (hc : B.c ∈ Set.Ioo 0 1) (hd : B.d ∈ Set.Ioo 0 1) (hk : B.k ≠ 0) :
    B.localCoefficient = B.eta ↔ B.s = B.distinguishedInput := by
  apply B.localCoefficient_eq_eta_iff (B.q_interior hc hd) (B.eta_pos_of_k_ne_zero hk)
  have h0 : 0 < B.rowRoot0 := Real.sqrt_pos.2 (mul_pos hc.1 (sub_pos.mpr hc.2))
  linarith [B.rowRoot1_nonneg]

/-- Equations (19)--(21) as an attained maximum over all input distributions
on the fixed interior channel. -/
theorem localCoefficient_maximum (B : Pair)
    (hc : B.c ∈ Set.Ioo 0 1) (hd : B.d ∈ Set.Ioo 0 1) :
    IsGreatest {z : ℝ | ∃ C : Pair, C.c = B.c ∧ C.d = B.d ∧
      z = C.localCoefficient} B.eta := by
  constructor
  · let ht := B.distinguishedInput_mem hc hd
    refine ⟨B.withInput B.distinguishedInput ⟨ht.1.le, ht.2.le⟩, rfl, rfl, ?_⟩
    exact (B.distinguishedInput_attains hc hd).symm
  · rintro z ⟨C, hcc, hdd, rfl⟩
    have he : C.eta = B.eta := by unfold eta; rw [hcc, hdd]
    rw [← he]
    exact C.localCoefficient_le_eta


/-- Guo's distribution-dependent comparison, using exactly the source paper's
interior positive-slope hypotheses. This is separate from the algebraic local
coefficient bound proved above. -/
theorem interior_sstar_le_eta (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    (hc : 0 < B.c) (hd : 0 < B.d) (hcd : B.c + B.d < 1) : B.sstar ≤ B.eta :=
  (Guo.interior_channel B hs hc hd hcd).1

theorem interior_sstar_eq_eta_iff (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    (hc : 0 < B.c) (hd : 0 < B.d) (hcd : B.c + B.d < 1) :
    B.sstar = B.eta ↔ B.s = B.distinguishedInput :=
  (Guo.interior_channel B hs hc hd hcd).2

/-- On the source theorem's domain, replacing s* by eta weakens every profile
bound. No uniqueness statement for boundary channels is inferred. -/
theorem interior_profile_comparison (B : Pair) {a : ℝ} (ha : 0 < a)
    (hs : B.s ∈ Set.Ioo 0 1) (hc : 0 < B.c) (hd : 0 < B.d)
    (hcd : B.c + B.d < 1) : profile a B.sstar ≤ profile a B.eta :=
  profile_mono ha (Guo.sstar_mem B) B.eta_mem (B.interior_sstar_le_eta hs hc hd hcd)

end
end Pair
end BinaryPair

namespace BinaryPair

/-- A concrete witness that the distinguished-input equality characterization
needs a nonconstant-channel hypothesis. -/
noncomputable def constantChannelExample : Pair :=
  ⟨1 / 3, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num⟩

theorem constantChannelExample_equality_nonunique :
    constantChannelExample.sstar = constantChannelExample.eta ∧
      constantChannelExample.s ≠ constantChannelExample.distinguishedInput := by
  have hi : constantChannelExample.independent := by
    right; right
    norm_num [Pair.k, constantChannelExample]
  have he : constantChannelExample.eta = 0 := by
    norm_num [Pair.eta, constantChannelExample]
  have hd : constantChannelExample.distinguishedInput = 1 / 2 := by
    let x := Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2))
    have hx : 0 < x := Real.sqrt_pos.2 (by norm_num)
    change x / (x + x) = 1 / 2
    field_simp [ne_of_gt (add_pos hx hx)]
    <;> ring
  constructor
  · rw [Guo.independent_sstar _ hi, he]
  · rw [hd]
    norm_num [constantChannelExample]

end BinaryPair
