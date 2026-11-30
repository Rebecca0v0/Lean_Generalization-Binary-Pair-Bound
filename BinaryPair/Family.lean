import BinaryPair.Trusted

/-!
# Consequences of the Chen--Nair results

The two trusted index ranges are joined here by composition.  All inverse
identities are used on the decreasing branch; symmetry is explicitly used for
posterior probabilities above one half.
-/

namespace BinaryPair

private theorem transferMap_congr {F G : ℝ → ℝ} (hF : TransferMap F)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = G t) : TransferMap G where
  mono := by
    intro x hx y hy hxy
    rw [← h x hx, ← h y hy]
    exact hF.mono hx hy hxy
  strictMono := by
    intro x hx y hy hxy
    rw [← h x hx, ← h y hy]
    exact hF.strictMono hx hy hxy
  zero := by
    rw [← h 0 (by norm_num)]
    exact hF.zero
  one := by
    rw [← h 1 (by norm_num)]
    exact hF.one
  concave := hF.concave.congr (fun _ hx => h _ hx)

/-- Lemma 5, including the index range crossing one. -/
theorem extended_transfer {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2) : TransferMap (transport a b) := by
  by_cases ha1 : 1 ≤ a
  · exact ChenNair.upper_transfer ha1 hab hb
  by_cases hb1 : b ≤ 1
  · exact ChenNair.lower_transfer ha hab hb1
  have ha0 : 0 < a := by linarith
  have hlow : TransferMap (transport a 1) :=
    ChenNair.lower_transfer ha (by linarith) (by norm_num)
  have hhigh : TransferMap (transport 1 b) :=
    ChenNair.upper_transfer (by norm_num) (by linarith) hb
  apply transferMap_congr (TransferMap.comp hhigh hlow)
  intro t ht
  have hp := ChenNair.inv_mem ha0 ht
  simp only [Function.comp_apply, transport]
  rw [ChenNair.left_inverse (a := 1) (by norm_num) hp]

/-- The composition identity holds on both halves of the probability interval. -/
theorem transport_phi {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Set.Icc 0 1) : transport a b (phi a p) = phi b p := by
  by_cases hp2 : p ≤ 1 / 2
  · unfold transport
    rw [ChenNair.left_inverse ha ⟨hp.1, hp2⟩]
  · have hreflect : 1 - p ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      constructor <;> linarith [hp.2]
    have hs : phi a p = phi a (1 - p) := (ChenNair.phi_symm ha hp).symm
    unfold transport
    rw [hs, ChenNair.left_inverse ha hreflect]
    exact ChenNair.phi_symm hb hp

theorem profile_mem {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc 0 1) :
    profile a t ∈ Set.Icc 0 1 := by
  have hp := profile_input_mem ht
  exact ChenNair.phi_mem ha ⟨hp.1, by linarith [hp.2]⟩

theorem transport_profile {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc 0 1) : transport a b (profile a t) = profile b t := by
  have hp := profile_input_mem ht
  exact transport_phi ha hb ⟨hp.1, by linarith [hp.2]⟩

@[simp] theorem profile_zero {a : ℝ} (ha : 0 < a) : profile a 0 = 0 := by
  simpa only [profile, Real.sqrt_zero, sub_zero] using ChenNair.phi_half ha

@[simp] theorem profile_one {a : ℝ} (ha : 0 < a) : profile a 1 = 1 := by
  simpa only [profile, Real.sqrt_one, sub_self, zero_div] using ChenNair.phi_zero ha

/-- The variance endpoint of the sharp profile. -/
theorem profile_two {t : ℝ} (ht : t ∈ Set.Icc 0 1) : profile 2 t = t := by
  have hp := profile_input_mem ht
  unfold profile
  rw [ChenNair.phi_two ⟨hp.1, by linarith [hp.2]⟩]
  convert Real.sq_sqrt ht.1 using 1 <;> ring

/-- The index-two inverse is the DSBS parameter used in the paper. -/
theorem phiInv_two {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    phiInv 2 t = (1 - Real.sqrt t) / 2 := by
  have h := ChenNair.left_inverse (a := 2) (by norm_num) (profile_input_mem ht)
  change phiInv 2 (profile 2 t) = (1 - Real.sqrt t) / 2 at h
  rwa [profile_two ht] at h

/-- The Hellinger endpoint of the sharp profile. -/
theorem profile_hellinger {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    profile (1 / 2) t = 1 - Real.sqrt (1 - t) := by
  have hp := profile_input_mem ht
  have hprod : ((1 - Real.sqrt t) / 2) * (1 - (1 - Real.sqrt t) / 2) =
      (1 - t) / 4 := by
    nlinarith [Real.sq_sqrt ht.1]
  have hs4 : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  unfold profile
  rw [ChenNair.phi_hellinger ⟨hp.1, by linarith [hp.2]⟩, hprod,
    Real.sqrt_div (sub_nonneg.mpr ht.2) 4, hs4]
  ring

theorem phi_antitone {a : ℝ} (ha : 0 < a) :
    AntitoneOn (phi a) (Set.Icc 0 (1 / 2)) := by
  intro p hp q hq hpq
  rcases lt_or_eq_of_le hpq with hlt | heq
  · exact (ChenNair.phi_strictAnti ha hp hq hlt).le
  · subst q
    exact le_rfl

theorem profile_mono {a : ℝ} (ha : 0 < a) :
    MonotoneOn (profile a) (Set.Icc 0 1) := by
  intro t ht u hu htu
  have hs := Real.sqrt_le_sqrt htu
  exact phi_antitone ha (profile_input_mem hu) (profile_input_mem ht) (by linarith)

theorem profile_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (profile a) (Set.Icc 0 1) := by
  intro t ht u hu htu
  have hs := Real.sqrt_lt_sqrt ht.1 htu
  exact ChenNair.phi_strictAnti ha (profile_input_mem hu) (profile_input_mem ht)
    (by linarith)

/-- Parameter order follows from the chord inequality for the transfer map. -/
theorem phi_parameter_mono {a b p : ℝ} (ha : 1 / 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2) (hp : p ∈ Set.Icc 0 1) :
    phi a p ≤ phi b p := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h := (extended_transfer ha hab hb).above_chord (ChenNair.phi_mem ha0 hp)
  rwa [transport_phi ha0 hb0 hp] at h

/-- Smaller inner indices have smaller decreasing-branch inverse values.
This is the direction required by Corollary 2; the printed proof reverses it. -/
theorem phiInv_parameter_mono {a b t : ℝ} (ha : 1 / 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2) (ht : t ∈ Set.Icc 0 1) :
    phiInv a t ≤ phiInv b t := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpa := ChenNair.inv_mem ha0 ht
  have hpb := ChenNair.inv_mem hb0 ht
  have horder := phi_parameter_mono ha hab hb
    (show phiInv a t ∈ Set.Icc 0 1 from ⟨hpa.1, by linarith [hpa.2]⟩)
  rw [ChenNair.right_inverse ha0 ht] at horder
  by_contra hnot
  have hlt : phiInv b t < phiInv a t := lt_of_not_ge hnot
  have hstrict := ChenNair.phi_strictAnti hb0 hpb hpa hlt
  rw [ChenNair.right_inverse hb0 ht] at hstrict
  linarith

end BinaryPair
