import BinaryPair.Basic
import Mathlib.Analysis.Convex.Function

/-!
# The scalar transfer argument

This file is independent of the imported information-theoretic results.  In
particular, the branch `x + y > 1` never evaluates a transfer map outside its
specified interval.  This repairs the out-of-domain expression in the printed
proofs of Theorems 1 and 2.
-/

namespace BinaryPair

/-- Membership in the closed probability interval. -/
def UnitInterval (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

theorem unitInterval_combo {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : UnitInterval x) (hy : UnitInterval y) :
    UnitInterval (a * x + b * y) := by
  constructor
  · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2),
      mul_nonneg hb (sub_nonneg.mpr hy.2)]

theorem unitInterval_mix {w u v : ℝ} (hw : UnitInterval w)
    (hu : UnitInterval u) (hv : UnitInterval v) :
    UnitInterval (w * u + (1 - w) * v) :=
  unitInterval_combo hw.1 (sub_nonneg.mpr hw.2) (by ring) hu hv

/-- The exact analytic properties used by the transfer proof. -/
structure TransferMap (F : ℝ → ℝ) : Prop where
  mono : MonotoneOn F (Set.Icc 0 1)
  strictMono : StrictMonoOn F (Set.Icc 0 1)
  zero : F 0 = 0
  one : F 1 = 1
  concave : ConcaveOn ℝ (Set.Icc 0 1) F

namespace TransferMap

variable {F G : ℝ → ℝ}

section
variable (hF : TransferMap F)
include hF

theorem range {x : ℝ} (hx : UnitInterval x) : UnitInterval (F x) := by
  constructor
  · have h := hF.mono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) hx hx.1
    simpa only [hF.zero] using h
  · have h := hF.mono hx (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hx.2
    simpa only [hF.one] using h

/-- Jensen's inequality for the two atoms of a binary posterior. -/
theorem jensen {w u v : ℝ} (hw : UnitInterval w)
    (hu : UnitInterval u) (hv : UnitInterval v) :
    w * F u + (1 - w) * F v ≤ F (w * u + (1 - w) * v) := by
  simpa only [smul_eq_mul] using
    hF.concave.2 hu hv hw.1 (sub_nonneg.mpr hw.2) (show w + (1 - w) = 1 by ring)

/-- A normalized concave map lies above the chord joining its endpoints. -/
theorem above_chord {x : ℝ} (hx : UnitInterval x) : x ≤ F x := by
  have h := hF.concave.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (a := 1 - x) (b := x) (sub_nonneg.mpr hx.2) hx.1
    (show 1 - x + x = 1 by ring)
  simpa only [smul_eq_mul, hF.zero, hF.one, mul_zero, mul_one, zero_add] using h

/-- The two-chord proof of subadditivity, entirely inside `[0,1]`. -/
theorem subadditive {x y : ℝ} (hx : UnitInterval x) (hy : UnitInterval y)
    (hxy : x + y ≤ 1) : F (x + y) ≤ F x + F y := by
  by_cases hz : x + y = 0
  · have hx0 : x = 0 := by linarith [hx.1, hy.1]
    have hy0 : y = 0 := by linarith [hx.1, hy.1]
    simp only [hx0, hy0, add_zero, hF.zero, le_refl]
  · have hpos : 0 < x + y := by
      rcases lt_or_eq_of_le (add_nonneg hx.1 hy.1) with hlt | heq
      · exact hlt
      · exact (hz heq.symm).elim
    have hsum : UnitInterval (x + y) := ⟨le_of_lt hpos, hxy⟩
    have ha : 0 ≤ x / (x + y) := div_nonneg hx.1 (le_of_lt hpos)
    have hb : 0 ≤ y / (x + y) := div_nonneg hy.1 (le_of_lt hpos)
    have hab : x / (x + y) + y / (x + y) = 1 := by
      field_simp [hz] <;> ring
    have hax : x / (x + y) * (x + y) = x := by
      field_simp [hz]
    have hby : y / (x + y) * (x + y) = y := by
      field_simp [hz]
    have h₁ := hF.concave.2 hsum
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) ha hb hab
    have h₂ := hF.concave.2 hsum
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) hb ha (by linarith :
        y / (x + y) + x / (x + y) = 1)
    simp only [smul_eq_mul, hF.zero, mul_zero, add_zero, hax] at h₁
    simp only [smul_eq_mul, hF.zero, mul_zero, add_zero, hby] at h₂
    calc
      F (x + y) = x / (x + y) * F (x + y) + y / (x + y) * F (x + y) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ F x + F y := add_le_add h₁ h₂

/-- The transfer principle, including the saturation branch above one. -/
theorem transfer {w u v x y : ℝ} (hw : UnitInterval w)
    (hu : UnitInterval u) (hv : UnitInterval v)
    (hx : UnitInterval x) (hy : UnitInterval y)
    (hE : w * u + (1 - w) * v ≤ x + y) :
    w * F u + (1 - w) * F v - F x ≤ F y := by
  have hmean := unitInterval_mix hw hu hv
  have hj := hF.jensen hw hu hv
  by_cases hxy : x + y ≤ 1
  · have hm := hF.mono hmean
      (show x + y ∈ Set.Icc 0 1 from ⟨add_nonneg hx.1 hy.1, hxy⟩) hE
    have hs := hF.subadditive hx hy hxy
    linarith
  · have htop := (hF.range hmean).2
    have hcx := hF.above_chord hx
    have hcy := hF.above_chord hy
    linarith

/-- Strictness in the source bound survives the transfer.  Consequently equality
in a transferred bound forces equality in its source bound. -/
theorem transfer_strict {w u v x y : ℝ} (hw : UnitInterval w)
    (hu : UnitInterval u) (hv : UnitInterval v)
    (hx : UnitInterval x) (hy : UnitInterval y)
    (hE : w * u + (1 - w) * v < x + y) :
    w * F u + (1 - w) * F v - F x < F y := by
  have hmean := unitInterval_mix hw hu hv
  have hj := hF.jensen hw hu hv
  by_cases hxy : x + y ≤ 1
  · have hm := hF.strictMono hmean
      (show x + y ∈ Set.Icc 0 1 from ⟨add_nonneg hx.1 hy.1, hxy⟩) hE
    have hs := hF.subadditive hx hy hxy
    linarith
  · have htop := (hF.range hmean).2
    have hcx := hF.above_chord hx
    have hcy := hF.above_chord hy
    linarith

/-- Equality can only occur when the original scalar bound is tight. -/
theorem source_eq_of_eq {w u v x y : ℝ} (hw : UnitInterval w)
    (hu : UnitInterval u) (hv : UnitInterval v)
    (hx : UnitInterval x) (hy : UnitInterval y)
    (hE : w * u + (1 - w) * v ≤ x + y)
    (heq : w * F u + (1 - w) * F v - F x = F y) :
    w * u + (1 - w) * v = x + y := by
  rcases lt_or_eq_of_le hE with hlt | he
  · have hstrict := hF.transfer_strict hw hu hv hx hy hlt
    linarith
  · exact he

end

/-- Composition supplies the cross case in extended concavity (Lemma 5). -/
theorem comp (hG : TransferMap G) (hF : TransferMap F) : TransferMap (G ∘ F) where
  mono := by
    intro x hx y hy hxy
    exact hG.mono (hF.range hx) (hF.range hy) (hF.mono hx hy hxy)
  strictMono := by
    intro x hx y hy hxy
    exact hG.strictMono (hF.range hx) (hF.range hy) (hF.strictMono hx hy hxy)
  zero := by simp only [Function.comp_apply, hF.zero, hG.zero]
  one := by simp only [Function.comp_apply, hF.one, hG.one]
  concave := by
    refine ⟨hF.concave.1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, Function.comp_apply]
    have hmid : UnitInterval (a * x + b * y) := unitInterval_combo ha hb hab hx hy
    have himage : UnitInterval (a * F x + b * F y) :=
      unitInterval_combo ha hb hab (hF.range hx) (hF.range hy)
    have hinner : a * F x + b * F y ≤ F (a * x + b * y) := by
      simpa only [smul_eq_mul] using hF.concave.2 hx hy ha hb hab
    have houter : a * G (F x) + b * G (F y) ≤ G (a * F x + b * F y) := by
      simpa only [smul_eq_mul] using hG.concave.2 (hF.range hx) (hF.range hy) ha hb hab
    exact houter.trans (hG.mono himage (hF.range hmid) hinner)

end TransferMap
end BinaryPair
