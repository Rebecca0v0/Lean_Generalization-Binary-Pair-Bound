import Mathlib.Analysis.Convex.Deriv
import BinaryPair.CurvatureTaylor
import BinaryPair.Family

/-!
# The upper-index curvature bound

The concave Chen--Nair transport has every secant slope bounded by its
right slope at zero. The centered Taylor ratio identifies this slope with
κ_α/κ₁. Consequently `(κ_α/κ₁) Φ₁ - Φ_α` is convex, which gives the
second-derivative comparison without differentiating the singular inverse
at the center.
-/
namespace BinaryPair
noncomputable section
open Filter
open scoped Topology

namespace TransferMap

lemma chord_from_zero {F : ℝ → ℝ} (hF : TransferMap F)
    {x y : ℝ} (hx : 0 ≤ x) (hy : UnitInterval y) (hxy : x ≤ y)
    (hy0 : 0 < y) : x / y * F y ≤ F x := by
  have hratio : x / y ≤ 1 := (div_le_one hy0).mpr hxy
  have h := hF.concave.2 hy
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (a := x / y) (b := 1 - x / y)
    (div_nonneg hx hy0.le) (sub_nonneg.mpr hratio)
    (by ring : x / y + (1 - x / y) = 1)
  simpa only [smul_eq_mul, hF.zero, mul_zero, add_zero,
    div_mul_cancel₀ _ (ne_of_gt hy0)] using h

/-- Every secant of a normalized concave transfer is bounded by any chord
from zero whose endpoint does not exceed the secant's right endpoint. -/
theorem increment_le_ratio {F : ℝ → ℝ} (hF : TransferMap F)
    {x y z : ℝ} (hx : UnitInterval x) (hy : UnitInterval y)
    (hxy : x ≤ y) (hz0 : 0 < z) (hzy : z ≤ y) :
    F y - F x ≤ (F z / z) * (y - x) := by
  have hy0 : 0 < y := hz0.trans_le hzy
  have hchord := hF.chord_from_zero hx.1 hy hxy hy0
  have hratio : F y / y ≤ F z / z := by
    apply (le_div_iff₀ hz0).mpr
    calc
      F y / y * z = z / y * F y := by ring
      _ ≤ F z := hF.chord_from_zero hz0.le hy hzy hy0
  calc
    F y - F x ≤ (F y / y) * (y - x) := by
      have hid : (F y / y) * (y - x) = F y - x / y * F y := by
        field_simp [ne_of_gt hy0] <;> ring
      rw [hid]
      linarith
    _ ≤ (F z / z) * (y - x) :=
      mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hxy)

end TransferMap

/-- The center curvature ratio bounds every increment of the actual
Shannon-to-α transport on its whole normalized interval. -/
theorem transport_increment_le_center {a x y : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hx : UnitInterval x)
    (hy : UnitInterval y) (hxy : x ≤ y) :
    transport 1 a y - transport 1 a x ≤
      (kappa a / kappa 1) * (y - x) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hF := ChenNair.upper_transfer (a := 1) (by norm_num) ha.1 ha.2
  by_cases hxy_eq : x = y
  · simp [hxy_eq]
  have hy0 : 0 < y := by
    have : x < y := lt_of_le_of_ne hxy hxy_eq
    exact lt_of_le_of_lt hx.1 this
  have hprob : ∀ᶠ p : ℝ in 𝓝[<] (1 / 2 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
  have hzero : Tendsto (phi 1) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
    have h := (hasDerivAt_phi_one
      (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num)).continuousAt.tendsto
    simpa only [ChenNair.phi_half (by norm_num : (0 : ℝ) < 1)] using
      h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun p : ℝ =>
      (phi a p / phi 1 p) * (y - x))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 ((kappa a / kappa 1) * (y - x))) :=
    ((phi_ratio_tendsto_center ha0).mono_left
      (nhdsLT_le_nhdsNE (1 / 2 : ℝ))).mul_const (y - x)
  apply le_of_tendsto hlim
  filter_upwards [hprob, self_mem_nhdsWithin,
    hzero.eventually_lt_const hy0] with p hp hp_half hpy
  have hp0 : 0 < phi 1 p := by
    have h := ChenNair.phi_strictAnti (by norm_num : (0 : ℝ) < 1)
      (show p ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨hp.1.le, le_of_lt hp_half⟩)
      (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num) hp_half
    simpa only [ChenNair.phi_half (by norm_num : (0 : ℝ) < 1)] using h
  have h := hF.increment_le_ratio hx hy hxy hp0 (le_of_lt hpy)
  rwa [transport_phi (by norm_num : (0 : ℝ) < 1) ha0 ⟨hp.1.le, hp.2.le⟩] at h

/-- In particular, the transport graph lies below its centered tangent. -/
theorem transport_le_center_mul {a x : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (hx : UnitInterval x) : transport 1 a x ≤ (kappa a / kappa 1) * x := by
  have h := transport_increment_le_center ha
    (show UnitInterval (0 : ℝ) by constructor <;> norm_num) hx hx.1
  have hF := ChenNair.upper_transfer (a := 1) (by norm_num) ha.1 ha.2
  simpa only [hF.zero, sub_zero] using h

/-- Convexity of the concrete Shannon function, derived from its positive
second derivative rather than imported as another trusted statement. -/
theorem convexOn_phi_one : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (phi 1) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioo (0 : ℝ) 1)
  · intro p hp
    exact (hasDerivAt_phi_one hp).differentiableAt.differentiableWithinAt
  · intro p hp
    exact (hasDerivAt_deriv_phi_one hp).differentiableAt.differentiableWithinAt
  · intro p hp
    change 0 ≤ deriv (deriv (phi 1)) p
    rw [deriv2_phi_one hp]
    exact le_of_lt (one_div_pos.mpr
      (mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (Real.log_pos (by norm_num))))

private lemma hasDerivAt_phi_actual (a : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (phi a) (deriv (phi a) p) p := by
  by_cases ha : a = 1
  · subst a
    exact (hasDerivAt_phi_one hp).differentiableAt.hasDerivAt
  · exact (hasDerivAt_phi ha hp).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_phi_actual (a : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (phi a)) (deriv (deriv (phi a)) p) p := by
  by_cases ha : a = 1
  · subst a
    exact (hasDerivAt_deriv_phi_one hp).differentiableAt.hasDerivAt
  · exact (hasDerivAt_deriv_phi ha hp).differentiableAt.hasDerivAt

/-- Local form of the curvature comparison. A transport increment bound on
`[z,1]` suffices on any open convex probability neighborhood whose Shannon
image stays in that interval. This also supports strict off-center bounds. -/
theorem curvature_le_of_transport_increment {a p L z : ℝ} {D : Set ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hz : 0 ≤ z)
    (hD : Convex ℝ D) (hDo : IsOpen D) (hp : p ∈ D)
    (hDprob : D ⊆ Set.Ioo (0 : ℝ) 1)
    (hDz : ∀ x ∈ D, z ≤ phi 1 x)
    (hinc : ∀ {x y : ℝ}, x ∈ Set.Icc z 1 → y ∈ Set.Icc z 1 → x ≤ y →
      transport 1 a y - transport 1 a x ≤ L * (y - x)) :
    deriv (deriv (phi a)) p ≤ L * deriv (deriv (phi 1)) p := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hF := ChenNair.upper_transfer (a := 1) (by norm_num) ha.1 ha.2
  let H : ℝ → ℝ := fun x => L * x - transport 1 a x
  have hHmono : MonotoneOn H (Set.Icc z 1) := by
    intro x hx y hy hxy
    have h := hinc hx hy hxy
    dsimp [H]
    linarith
  have hHconvex : ConvexOn ℝ (Set.Icc z 1) H := by
    refine ⟨convex_Icc z 1, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := hF.concave.2 (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hz.trans hx.1, hx.2⟩)
      (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hz.trans hy.1, hy.2⟩) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    dsimp [H]
    nlinarith
  have himage : ∀ x ∈ D, phi 1 x ∈ Set.Icc z 1 := by
    intro x hx
    have hxprob := hDprob hx
    exact ⟨hDz x hx,
      (ChenNair.phi_mem (by norm_num : (0 : ℝ) < 1) ⟨hxprob.1.le, hxprob.2.le⟩).2⟩
  let G : ℝ → ℝ := fun x => L * phi 1 x - phi a x
  have hG : ∀ x ∈ D, G x = H (phi 1 x) := by
    intro x hx
    dsimp [G, H]
    rw [transport_phi (by norm_num : (0 : ℝ) < 1) ha0
      ⟨(hDprob hx).1.le, (hDprob hx).2.le⟩]
  have hGconvex : ConvexOn ℝ D G := by
    refine ⟨hD, ?_⟩
    intro x hx y hy u v hu hv huv
    have hcombo := hD hx hy hu hv huv
    have hinner := convexOn_phi_one.2 (hDprob hx) (hDprob hy) hu hv huv
    have hmid := (convex_Icc z 1) (himage x hx) (himage y hy) hu hv huv
    have houter := hHconvex.2 (himage x hx) (himage y hy) hu hv huv
    have hmono := hHmono (himage _ hcombo) hmid hinner
    rw [hG _ hcombo, hG x hx, hG y hy]
    exact hmono.trans houter
  let G' : ℝ → ℝ := fun x => L * deriv (phi 1) x - deriv (phi a) x
  have hGderiv : ∀ x ∈ D, HasDerivAt G (G' x) x := by
    intro x hx
    exact ((hasDerivAt_phi_actual 1 (hDprob hx)).const_mul L).sub
      (hasDerivAt_phi_actual a (hDprob hx))
  have hG'mono : MonotoneOn G' D := by
    intro x hx y hy hxy
    have h := hGconvex.monotoneOn_deriv
      (fun t ht => (hGderiv t ht).differentiableAt) hx hy hxy
    rwa [(hGderiv x hx).deriv, (hGderiv y hy).deriv] at h
  have hG'second : HasDerivAt G'
      (L * deriv (deriv (phi 1)) p - deriv (deriv (phi a)) p) p :=
    ((hasDerivAt_deriv_phi_actual 1 (hDprob hp)).const_mul L).sub
      (hasDerivAt_deriv_phi_actual a (hDprob hp))
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hG'second).mono_left
    (nhdsGT_le_nhdsNE p)
  have hnonneg : 0 ≤ L * deriv (deriv (phi 1)) p - deriv (deriv (phi a)) p := by
    apply le_of_tendsto hlim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hDo.mem_nhds hp),
      self_mem_nhdsWithin] with q hq hpq
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hG'mono hp hq (le_of_lt hpq)))
      (sub_nonneg.mpr (le_of_lt hpq))
  linarith

/-- The actual second-derivative bound throughout the upper index range. -/
theorem deriv2_phi_le_center_ratio {a p : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (phi a)) p ≤
      (kappa a / kappa 1) * deriv (deriv (phi 1)) p := by
  apply curvature_le_of_transport_increment (z := 0) ha (by norm_num)
    (convex_Ioo (0 : ℝ) 1) isOpen_Ioo hp (fun _ hx => hx)
  · intro x hx
    exact (ChenNair.phi_mem (by norm_num : (0 : ℝ) < 1) ⟨hx.1.le, hx.2.le⟩).1
  · intro x y hx hy hxy
    exact transport_increment_le_center ha hx hy hxy

/-- Equation (18)'s upper-range value: the normalized curvature never
exceeds one, including the separately defined Shannon member. -/
theorem curvatureRatio_le_one {a p : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 2) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    curvatureRatio a p ≤ 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hk := kappa_pos ha0
  have hk1 := kappa_pos (by norm_num : (0 : ℝ) < 1)
  have hp01 : 0 < 4 * p * (1 - p) :=
    mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2)
  have h := mul_le_mul_of_nonneg_left (deriv2_phi_le_center_ratio ha hp) hp01.le
  have hunit : 4 * p * (1 - p) * deriv (deriv (phi 1)) p = kappa 1 := by
    have h := curvatureRatio_one hp
    simpa only [one_mul] using (div_eq_iff (ne_of_gt hk1)).mp h
  have hright : 4 * p * (1 - p) *
      ((kappa a / kappa 1) * deriv (deriv (phi 1)) p) = kappa a := by
    calc
      _ = (kappa a / kappa 1) *
          (4 * p * (1 - p) * deriv (deriv (phi 1)) p) := by ring
      _ = kappa a := by rw [hunit, div_mul_cancel₀ _ (ne_of_gt hk1)]
  rw [hright] at h
  exact (div_le_one hk).mpr h

/-- The upper bound is attained by the balanced input. -/
theorem curvatureRatio_upper_max {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, curvatureRatio a p ≤ 1) ∧
      curvatureRatio a (1 / 2) = 1 := by
  exact ⟨fun _ hp => curvatureRatio_le_one ha hp,
    curvatureRatio_half (lt_of_lt_of_le (by norm_num) ha.1)⟩

end
end BinaryPair
