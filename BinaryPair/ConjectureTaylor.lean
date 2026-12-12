import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import BinaryPair.Functions

/-!
# Real-power expansions for the weak-channel counterexamples

Taylor's theorem is applied on the positive half-line at one. Averaging the
two opposite displacements cancels both odd terms, leaving an explicit
fourth-order term for the symmetric power sum.
-/

namespace BinaryPair
open Filter
open scoped Topology

private lemma iteratedDerivWithin_rpow_pos (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin n (fun y : ℝ => y ^ a) (Set.Ioi 0) x =
      (∏ i ∈ Finset.range n, (a - i)) * x ^ (a - n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
    have he : iteratedDerivWithin n (fun y : ℝ => y ^ a) (Set.Ioi 0) =ᶠ[𝓝 x]
        (fun y : ℝ => (∏ i ∈ Finset.range n, (a - i)) * y ^ (a - n)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := a - n)
      (Or.inl hx.ne')).const_mul (∏ i ∈ Finset.range n, (a - i))
    rw [he.deriv_eq, hd.deriv, Finset.prod_range_succ, Nat.cast_succ,
      sub_add_eq_sub_sub, mul_assoc]

private lemma rpow_taylor_at_one (a : ℝ) (n : ℕ) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun z : ℝ => (1 + z) ^ a -
        taylorWithinEval (fun x : ℝ => x ^ a) n (Set.Ioi 0) 1 (1 + z))
      (fun z => z ^ n) := by
  have hs : ContDiffOn ℝ n (fun x : ℝ => x ^ a) (Set.Ioi 0) :=
    fun x hx => (Real.contDiffAt_rpow_const_of_ne (x := x) (p := a) (n := n)
      (ne_of_gt hx)).contDiffWithinAt
  have ht := taylor_isLittleO (convex_Ioi (0 : ℝ))
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hs
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] at ht
  have hshift : Tendsto (fun z : ℝ => 1 + z) (𝓝 0) (𝓝 1) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun z : ℝ => 1 + z)).tendsto 0
  simpa only [Function.comp_def, add_sub_cancel_left] using ht.comp_tendsto hshift

/-- The second-order expansion used for the outer power. -/
theorem rpow_expansion_two (v : ℝ) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun u : ℝ => (1 + u) ^ v - 1 - v * u - v * (v - 1) / 2 * u ^ 2)
      (fun u => u ^ 2) := by
  apply (rpow_taylor_at_one v 2).congr_left
  intro u
  have hd (n : ℕ) := iteratedDerivWithin_rpow_pos v n zero_lt_one
  simp only [taylor_within_apply, hd, smul_eq_mul]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

/-- The fourth-order expansion of the symmetric power sum. -/
theorem symm_rpow_expansion (a : ℝ) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun z : ℝ => ((1 + z) ^ a + (1 - z) ^ a) / 2 - 1 -
        a * (a - 1) / 2 * z ^ 2 - a * (a - 1) * (a - 2) * (a - 3) / 24 * z ^ 4)
      (fun z => z ^ 4) := by
  have hpos := rpow_taylor_at_one a 4
  have hneg : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun z : ℝ => -z)).tendsto 0
  have hrev := hpos.comp_tendsto hneg
  have hfour (z : ℝ) : (-z) ^ 4 = z ^ 4 := by ring
  simp only [Function.comp_def, hfour, ← sub_eq_add_neg] at hrev
  apply ((hpos.add hrev).const_mul_left (1 / 2 : ℝ)).congr_left
  intro z
  have hd (n : ℕ) := iteratedDerivWithin_rpow_pos a n zero_lt_one
  simp only [taylor_within_apply, hd, smul_eq_mul]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

end BinaryPair
