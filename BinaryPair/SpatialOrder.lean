import BinaryPair.SpatialContinuity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Strict decrease on the left branch of Φ

Symmetrizing a strictly convex function gives strict decrease up to the
midpoint. This also treats zero, where derivatives of the power or the
Shannon term need not exist.
-/

namespace BinaryPair

/-- Both y and its reflection are strictly inside the chord from x to 1-x. -/
private lemma symmetrized_strictAnti {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) :
    StrictAntiOn (fun p => f p + f (1 - p)) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hd : 0 < 1 - 2 * x := by linarith [hy.2]
  let u := (1 - x - y) / (1 - 2 * x)
  let v := (y - x) / (1 - 2 * x)
  have hu : 0 < u := div_pos (by linarith [hy.2]) hd
  have hv : 0 < v := div_pos (sub_pos.mpr hxy) hd
  have huv : u + v = 1 := by
    unfold u v
    field_simp [hd.ne']
    ring
  have hy₁ : u * x + v * (1 - x) = y := by
    unfold u v
    field_simp [hd.ne']
    ring
  have hy₂ : v * x + u * (1 - x) = 1 - y := by linarith only [hy₁, huv]
  have hx₀ : x ∈ Set.Ici (0 : ℝ) := hx.1
  have hx₁ : 1 - x ∈ Set.Ici (0 : ℝ) := by
    exact show 0 ≤ 1 - x by linarith [hx.2]
  have hne : x ≠ 1 - x := by linarith
  have h₁ := hf.2 hx₀ hx₁ hne hu hv huv
  have h₂ := hf.2 hx₀ hx₁ hne hv hu ((add_comm v u).trans huv)
  simp only [smul_eq_mul, hy₁, hy₂] at h₁ h₂
  calc
    f y + f (1 - y) < (u * f x + v * f (1 - x)) +
        (v * f x + u * f (1 - x)) := add_lt_add h₁ h₂
    _ = f x + f (1 - x) := by linear_combination (f x + f (1 - x)) * huv

/-- Strict decrease follows from convexity of x log x at one, strict
concavity of powers below one, and strict convexity of powers above one. -/
theorem phi_strictAnti_formula {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (phi a) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase {p : ℝ} (hp : p ∈ Set.Icc 0 (1 / 2)) : 0 ≤ p ^ a + (1 - p) ^ a :=
    add_nonneg (Real.rpow_nonneg hp.1 a) (Real.rpow_nonneg (by linarith [hp.2] : 0 ≤ 1 - p) a)
  rcases lt_trichotomy a 1 with hlt | rfl | hgt
  · have hs := symmetrized_strictAnti (Real.strictConcaveOn_rpow ha hlt).neg hx hy hxy
    change -(y ^ a) + -((1 - y) ^ a) < -(x ^ a) + -((1 - x) ^ a) at hs
    have hp := Real.rpow_lt_rpow (hbase hx)
      (show x ^ a + (1 - x) ^ a < y ^ a + (1 - y) ^ a by linarith only [hs])
      (renyiExponent_pos ha hlt.ne)
    simp only [phi, if_neg hlt.ne, Real.rpow_eq_pow]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hp 1)
      (div_pos ha (sub_pos.mpr hlt))) 1
  · have hs := symmetrized_strictAnti Real.strictConvexOn_mul_log hx hy hxy
    rw [phi_one, phi_one]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (neg_lt_neg hs) hlog) 1
  · have hs := symmetrized_strictAnti (strictConvexOn_rpow hgt) hx hy hxy
    have hp := Real.rpow_lt_rpow (hbase hy) hs (renyiExponent_pos ha hgt.ne')
    simp only [phi, if_neg hgt.ne', Real.rpow_eq_pow]
    exact sub_lt_sub_left (mul_lt_mul_of_neg_left (sub_lt_sub_right hp 1)
      (div_neg_of_pos_of_neg ha (sub_neg.mpr hgt))) 1

end BinaryPair
