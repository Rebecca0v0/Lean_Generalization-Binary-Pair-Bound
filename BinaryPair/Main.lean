import BinaryPair.Family
import BinaryPair.Hellinger

/-! The new manuscript's transfer theorems, relative only to `Trusted.lean`.
Theorem names follow the manuscript, with all parameter ranges explicit. -/
namespace BinaryPair

/-- The pointwise form of Theorem 3; it also transfers channel-wide bounds. -/
theorem entropy_transfer (B : Pair) {a b p : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hp : p ∈ Set.Icc 0 1) (hsource : B.entropy (phi a) ≤ phi a p) :
    B.entropy (phi b) ≤ phi b p := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hE : B.q * phi a B.u + (1 - B.q) * phi a B.v ≤ phi a B.s + phi a p := by
    unfold Pair.entropy Pair.expect at hsource
    linarith
  have h := (extended_transfer ha hab hb).transfer B.q_mem
    (ChenNair.phi_mem ha0 B.u_mem) (ChenNair.phi_mem ha0 B.v_mem)
    (ChenNair.phi_mem ha0 B.hs) (ChenNair.phi_mem ha0 hp) hE
  rw [transport_phi ha0 hb0 B.u_mem, transport_phi ha0 hb0 B.v_mem,
    transport_phi ha0 hb0 B.hs, transport_phi ha0 hb0 hp] at h
  exact h

/-- Equality in a transferred inequality forces equality in its source. -/
theorem entropy_transfer_eq_source (B : Pair) {a b p : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (hp : p ∈ Set.Icc 0 1) (hsource : B.entropy (phi a) ≤ phi a p)
    (heq : B.entropy (phi b) = phi b p) :
    B.entropy (phi a) = phi a p := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hE : B.q * phi a B.u + (1 - B.q) * phi a B.v ≤ phi a B.s + phi a p := by
    unfold Pair.entropy Pair.expect at hsource
    linarith
  have ht : B.q * transport a b (phi a B.u) +
      (1 - B.q) * transport a b (phi a B.v) - transport a b (phi a B.s) =
        transport a b (phi a p) := by
    rw [transport_phi ha0 hb0 B.u_mem, transport_phi ha0 hb0 B.v_mem,
      transport_phi ha0 hb0 B.hs, transport_phi ha0 hb0 hp]
    exact heq
  have h := (extended_transfer ha hab hb).source_eq_of_eq B.q_mem
    (ChenNair.phi_mem ha0 B.u_mem) (ChenNair.phi_mem ha0 B.v_mem)
    (ChenNair.phi_mem ha0 B.hs) (ChenNair.phi_mem ha0 hp) hE ht
  unfold Pair.entropy Pair.expect
  linarith

/-- Theorem 1, inequality (11), including deterministic pairs. -/
theorem theorem1 (B : Pair) {a : ℝ} (ha : a ∈ Set.Icc 1 2) :
    B.entropy (phi a) ≤ profile a B.sstar := by
  have hp := profile_input_mem (Guo.sstar_mem B)
  exact entropy_transfer B (by norm_num) ha.1 ha.2
    ⟨hp.1, by linarith [hp.2]⟩ (Guo.sharp B)

/-- The difficult direction of Theorem 1's equality characterization. -/
theorem theorem1_equality_only (B : Pair) {a : ℝ} (ha : a ∈ Set.Icc 1 2)
    (heq : B.entropy (phi a) = profile a B.sstar) :
    B.independent ∨ B.dsbs := by
  have hp := profile_input_mem (Guo.sstar_mem B)
  exact (Guo.sharp_eq_iff B).mp (entropy_transfer_eq_source B
    (by norm_num) ha.1 ha.2 ⟨hp.1, by linarith [hp.2]⟩ (Guo.sharp B) heq)

/-- Proposition 1, Shannon endpoint (6). -/
theorem entropy_shannon (B : Pair) :
    B.entropy (phi 1) = binaryEntropy B.s - B.expect binaryEntropy := by
  calc
    B.entropy (phi 1) = B.entropy (fun p => 1 - binaryEntropy p) :=
      B.entropy_congr (fun p _ => phi_one p)
    _ = binaryEntropy B.s - B.expect binaryEntropy := B.entropy_one_sub binaryEntropy

/-- Proposition 1, variance endpoint (7), in a form valid at zero output masses. -/
theorem entropy_two (B : Pair) : B.entropy (phi 2) = 4 * B.variance := by
  calc
    B.entropy (phi 2) = B.entropy (fun p => (2 * p - 1) ^ 2) := by
      unfold Pair.entropy Pair.expect
      rw [ChenNair.phi_two B.u_mem, ChenNair.phi_two B.v_mem,
        ChenNair.phi_two B.hs]
    _ = 4 * B.variance := B.quadratic_entropy

/-- Corollary 1, inequality (14). -/
theorem variance_bound (B : Pair) : B.variance ≤ B.sstar / 4 := by
  have h := theorem1 B (a := 2) (by norm_num)
  rw [entropy_two, profile_two (Guo.sstar_mem B)] at h
  linarith

/-- The half-index entropy is the concrete Hellinger functional. -/
theorem entropy_half (B : Pair) : B.entropy (phi (1 / 2)) = B.entropy hellinger := by
  unfold Pair.entropy Pair.expect
  rw [ChenNair.phi_hellinger B.u_mem, ChenNair.phi_hellinger B.v_mem,
    ChenNair.phi_hellinger B.hs]
  rfl

/-- Theorem 2, the channel-wide bound (23) on the full interval. -/
theorem theorem2 (B : Pair) {a : ℝ} (ha : a ∈ Set.Icc (1 / 2) 2) :
    B.entropy (phi a) ≤ profile a B.eta := by
  have hbase : B.entropy (phi (1 / 2)) ≤ profile (1 / 2) B.eta := by
    rw [entropy_half, profile_hellinger B.eta_mem]
    exact B.hellinger_bound
  have hp := profile_input_mem B.eta_mem
  exact entropy_transfer B (by norm_num) ha.1 ha.2
    ⟨hp.1, by linarith [hp.2]⟩ hbase

/-- The assertion S(a,b) of equation (24), using the concrete branch inverse. -/
def Admissible (a b : ℝ) : Prop :=
  ∀ B : Pair, B.entropy (phi a) ≤ phi a (phiInv b B.sstar)

/-- Theorem 3, with the missing lower bound on the source index made explicit. -/
theorem theorem3 {a b g : ℝ} (hb : 1 / 2 ≤ b) (hba : b ≤ a) (ha : a ≤ 2)
    (hg : g ∈ Set.Icc (1 / 2) 2) (h : Admissible b g) : Admissible a g := by
  intro B
  have hp := ChenNair.inv_mem (by linarith : 0 < g) (Guo.sstar_mem B)
  exact entropy_transfer B hb hba ha ⟨hp.1, by linarith [hp.2]⟩ (h B)

end BinaryPair

namespace BinaryPair

/-- Every independent pair saturates every member of the family. -/
theorem independent_equality (B : Pair) {a : ℝ} (ha : 0 < a)
    (h : B.independent) : B.entropy (phi a) = profile a B.sstar := by
  rw [B.entropy_independent h, Guo.independent_sstar B h, profile_zero ha]

/-- The DSBS profile agrees with the value at either crossover probability. -/
theorem dsbs_equality (B : Pair) {a : ℝ} (ha : 0 < a)
    (h : B.dsbs) : B.entropy (phi a) = profile a B.sstar := by
  rw [B.dsbs_entropy h (phi a) (fun p hp => ChenNair.phi_symm ha hp)
    (ChenNair.phi_half ha), Guo.dsbs_sstar B h]
  unfold profile
  rw [Real.sqrt_sq_eq_abs]
  by_cases hc : B.c ≤ 1 / 2
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * B.c)]
    congr 1
    ring
  · rw [abs_of_nonpos (by linarith : 1 - 2 * B.c ≤ 0)]
    have he : (1 - -(1 - 2 * B.c)) / 2 = 1 - B.c := by ring
    rw [he, ChenNair.phi_symm ha B.hc]

/-- Theorem 1, complete equality characterization. -/
theorem theorem1_eq_iff (B : Pair) {a : ℝ} (ha : a ∈ Set.Icc 1 2) :
    B.entropy (phi a) = profile a B.sstar ↔ B.independent ∨ B.dsbs := by
  constructor
  · exact theorem1_equality_only B ha
  · intro h
    rcases h with hi | hd
    · exact independent_equality B (by linarith [ha.1]) hi
    · exact dsbs_equality B (by linarith [ha.1]) hd

/-- Corollary 1, complete equality characterization. -/
theorem variance_eq_iff (B : Pair) :
    B.variance = B.sstar / 4 ↔ B.independent ∨ B.dsbs := by
  have h := theorem1_eq_iff B (a := 2) (by norm_num)
  rw [entropy_two, profile_two (Guo.sstar_mem B)] at h
  constructor
  · intro he
    apply h.mp
    linarith
  · intro he
    have := h.mpr he
    linarith

/-- Corollary 2, with the inverse comparison in its correct direction. -/
theorem corollary2 {a b : ℝ} (ha : a ∈ Set.Icc 1 2)
    (hb : b ∈ Set.Icc (1 / 2) 2) : Admissible a b := by
  intro B
  have ht := Guo.sstar_mem B
  have hi := phiInv_parameter_mono hb.1 hb.2 (by norm_num : (2 : ℝ) ≤ 2) ht
  have hp := ChenNair.inv_mem (by linarith : 0 < b) ht
  have htwo := ChenNair.inv_mem (by norm_num : (0 : ℝ) < 2) ht
  have hanti := phi_antitone (by linarith [ha.1] : 0 < a) hp htwo hi
  rw [phiInv_two ht] at hanti
  exact (theorem1 B ha).trans hanti

/-- The DSBS attaining a prescribed contraction coefficient. -/
noncomputable def extremizer (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Pair where
  s := 1 / 2
  c := (1 - Real.sqrt t) / 2
  d := (1 - Real.sqrt t) / 2
  hs := by norm_num
  hc := ⟨(profile_input_mem ht).1, by linarith [(profile_input_mem ht).2]⟩
  hd := ⟨(profile_input_mem ht).1, by linarith [(profile_input_mem ht).2]⟩

lemma extremizer_dsbs (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (extremizer t ht).dsbs := ⟨rfl, rfl⟩

lemma extremizer_sstar (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (extremizer t ht).sstar = t := by
  rw [Guo.dsbs_sstar _ (extremizer_dsbs t ht)]
  change (1 - 2 * ((1 - Real.sqrt t) / 2)) ^ 2 = t
  convert Real.sq_sqrt ht.1 using 1 <;> ring

/-- Equation (13) as an attained greatest value, avoiding a spurious `max`
over a possibly unbounded or empty set. Also valid at the endpoints. -/
theorem sharp_maximum {a t : ℝ} (ha : a ∈ Set.Icc 1 2)
    (ht : t ∈ Set.Icc 0 1) :
    IsGreatest {z : ℝ | ∃ B : Pair, B.sstar ≤ t ∧ z = B.entropy (phi a)}
      (profile a t) := by
  constructor
  · refine ⟨extremizer t ht, ?_, ?_⟩
    · simpa only [extremizer_sstar] using (le_refl t)
    · have h := dsbs_equality (extremizer t ht) (by linarith [ha.1] : 0 < a)
        (extremizer_dsbs t ht)
      rw [extremizer_sstar] at h
      exact h.symm
  · rintro z ⟨B, hBt, rfl⟩
    exact (theorem1 B ha).trans
      (profile_mono (by linarith [ha.1] : 0 < a) (Guo.sstar_mem B) ht hBt)

/-- Lemma 4, identity (22), expressed with the paper's Phi notation. -/
theorem lemma4 (B : Pair) :
    B.entropy (phi (1 / 2)) =
      Real.sqrt (1 - (2 * B.s - 1) ^ 2) * profile (1 / 2) B.eta := by
  rw [entropy_half, profile_hellinger B.eta_mem]
  exact B.hellinger_identity_tau

/-- Remark 3: equality at the Hellinger endpoint for every balanced input. -/
theorem theorem2_half_equality (B : Pair) (hs : B.s = 1 / 2) :
    B.entropy (phi (1 / 2)) = profile (1 / 2) B.eta := by
  rw [entropy_half, profile_hellinger B.eta_mem]
  exact B.hellinger_balanced hs

/-- A replacement coefficient that works for all input laws on this fixed
channel must be at least eta. Only its half-index bound is needed. -/
theorem eta_optimal (B : Pair) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hbound : ∀ C : Pair, C.c = B.c → C.d = B.d →
      C.entropy (phi (1 / 2)) ≤ profile (1 / 2) t) : B.eta ≤ t := by
  let C : Pair := ⟨1 / 2, B.c, B.d, by norm_num, B.hc, B.hd⟩
  have h := hbound C rfl rfl
  rw [entropy_half, profile_hellinger ht] at h
  have hopt := C.eta_optimal_at_balanced (by rfl) t ht h
  exact hopt

end BinaryPair
