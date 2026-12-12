import BinaryPair.ConjectureTaylor

/-!
# Fourth-order expansion at the balanced input

For the signed bias z, the quadratic coefficient of Φₐ((1-z)/2) is positive.
The ratio of the quartic to the quadratic coefficient is strictly larger than
1/6 throughout [1/2,1). This strict inequality drives the weak-channel example.
-/

namespace BinaryPair
open Asymptotics Filter
open scoped Topology

/-- Substitute an even expansion with zero constant term into the power
function at one. The quadratic term of the outer expansion contributes at
order four. -/
private theorem compose_rpow_fourth {u : ℝ → ℝ} {b c : ℝ} (v : ℝ)
    (hu : IsLittleO (𝓝 (0 : ℝ)) (fun z => u z - b * z ^ 2 - c * z ^ 4)
      (fun z => z ^ 4)) :
    IsLittleO (𝓝 (0 : ℝ)) (fun z => (1 + u z) ^ v - 1 - v * b * z ^ 2 -
      (v * c + v * (v - 1) / 2 * b ^ 2) * z ^ 4) (fun z => z ^ 4) := by
  have h42 : IsLittleO (𝓝 (0 : ℝ)) (fun z => z ^ 4) (fun z => z ^ 2) :=
    isLittleO_pow_pow (by decide : 2 < 4)
  have h2 : IsLittleO (𝓝 (0 : ℝ)) (fun z => u z - b * z ^ 2) (fun z => z ^ 2) := by
    apply ((hu.trans h42).add (h42.const_mul_left c)).congr_left
    intro z
    ring
  have hb := (isBigO_refl (fun z : ℝ => z ^ 2) (𝓝 0)).const_mul_left b
  have huO : IsBigO (𝓝 (0 : ℝ)) u (fun z => z ^ 2) :=
    (h2.add_isBigO hb).congr_left (fun _ => sub_add_cancel _ _)
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := by
    apply huO.trans_tendsto
    simpa using (tendsto_id : Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0)).pow 2
  have hsq : IsLittleO (𝓝 (0 : ℝ)) (fun z => u z ^ 2 - b ^ 2 * z ^ 4)
      (fun z => z ^ 4) := by
    apply (h2.mul_isBigO (huO.add hb)).congr <;> intro z <;> ring
  have hp : IsLittleO (𝓝 (0 : ℝ))
      (fun z => (1 + u z) ^ v - 1 - v * u z - v * (v - 1) / 2 * u z ^ 2)
      (fun z => z ^ 4) := by
    apply (((rpow_expansion_two v).comp_tendsto hu0).trans_isBigO (huO.pow 2)).congr_right
    intro z
    ring
  apply ((hp.add (hu.const_mul_left v)).add
    (hsq.const_mul_left (v * (v - 1) / 2))).congr_left
  intro z
  ring

/-- Factor out the central value of the sum of powers. -/
private theorem phi_centered_formula {a z : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hz : z ∈ Set.Ioo (-1) 1) :
    phi a ((1 - z) / 2) =
      (a - 1)⁻¹ * (((((1 + z) ^ a + (1 - z) ^ a) / 2) ^
        ((Real.log a / Real.log 2) / (a - 1))) - 1) := by
  have h2 : 0 < (2 : ℝ) := by norm_num
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hm : 0 ≤ 1 - z := sub_nonneg.mpr hz.2.le
  have hp : 0 ≤ 1 + z := by linarith [hz.1]
  have hbase : 0 ≤ ((1 + z) ^ a + (1 - z) ^ a) / 2 :=
    div_nonneg (add_nonneg (Real.rpow_nonneg hp a) (Real.rpow_nonneg hm a)) h2.le
  have hsum : ((1 - z) / 2) ^ a + (1 - (1 - z) / 2) ^ a =
      (2 : ℝ) ^ (1 - a) * (((1 + z) ^ a + (1 - z) ^ a) / 2) := by
    rw [show 1 - (1 - z) / 2 = (1 + z) / 2 by ring, Real.div_rpow hm h2.le,
      Real.div_rpow hp h2.le, Real.rpow_sub h2, Real.rpow_one]
    ring
  have hcenter : ((2 : ℝ) ^ (1 - a)) ^ ((Real.log a / Real.log 2) / (a - 1)) = a⁻¹ := by
    rw [← Real.rpow_mul h2.le, Real.rpow_def_of_pos h2,
      show Real.log 2 * ((1 - a) * (Real.log a / Real.log 2 / (a - 1))) = -Real.log a by
        field_simp [hlog, sub_ne_zero.mpr ha1]
        ring,
      Real.exp_neg, Real.exp_log ha]
  simp only [phi, if_neg ha1, Real.rpow_eq_pow]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg h2.le _) hbase, hcenter]
  field_simp [ha.ne', sub_ne_zero.mpr ha1, sub_ne_zero.mpr ha1.symm]
  ring

/-- The tangent-line bound for log at the reciprocal gives a strict gap
even for indices arbitrarily close to one. -/
private theorem quartic_ratio_gt {a v : ℝ} (ha : a ∈ Set.Ico (1 / 2) 1)
    (hv : (a - 1) * v = Real.log a / Real.log 2) :
    2 < 12 * ((a - 2) * (a - 3) / 12 + a * (a - 1) * (v - 1) / 4) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : a - 1 ≤ a * Real.log a := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
    rw [Real.log_inv] at h
    have hh := mul_le_mul_of_nonneg_left h ha0.le
    rw [mul_sub, mul_inv_cancel₀ ha0.ne'] at hh
    linarith
  have hlog_lower : 3 / 5 < Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < (4 / 5 : ℝ) ^ 3)
    rw [Real.log_inv, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  have hgap : 3 < 2 * (a + 2) * Real.log 2 := by
    linarith [mul_nonneg (sub_nonneg.mpr ha.1) hlog.le]
  have hpos : 0 < 2 * (1 - a) * (a + 2) + 3 * a * (Real.log a / Real.log 2) := by
    rw [← mul_div_assoc, add_div' _ _ _ hlog.ne']
    apply div_pos _ hlog
    linarith [mul_lt_mul_of_pos_left hgap (sub_pos.mpr ha.2)]
  rw [← hv] at hpos
  linarith

/-- Fourth-order expansion of the actual Φ family in the signed bias. -/
theorem phi_fourth_expansion {a : ℝ} (ha : a ∈ Set.Ico (1 / 2) 1) :
    ∃ A T : ℝ, 0 < A ∧ 2 < 12 * T ∧
      IsLittleO (𝓝 (0 : ℝ)) (fun z : ℝ => phi a ((1 - z) / 2) -
        A * z ^ 2 - A * T * z ^ 4) (fun z => z ^ 4) := by
  let v := Real.log a / Real.log 2 / (a - 1)
  have ha0 : 0 < a := by linarith [ha.1]
  have hn : a - 1 ≠ 0 := sub_ne_zero.mpr ha.2.ne
  have hv : 0 < v := div_pos_of_neg_of_neg
    (div_neg_of_neg_of_pos (Real.log_neg ha0 ha.2) (Real.log_pos (by norm_num)))
    (sub_neg.mpr ha.2)
  refine ⟨a * v / 2, (a - 2) * (a - 3) / 12 + a * (a - 1) * (v - 1) / 4,
    by positivity, quartic_ratio_gt ha (mul_div_cancel₀ _ hn), ?_⟩
  let u := fun z : ℝ => ((1 + z) ^ a + (1 - z) ^ a) / 2 - 1
  have h := compose_rpow_fourth (u := u) v (symm_rpow_expansion a)
  apply (h.const_mul_left (a - 1)⁻¹).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with z hz
  rw [phi_centered_formula ha0 ha.2.ne hz]
  rw [show 1 + u z = ((1 + z) ^ a + (1 - z) ^ a) / 2 by unfold u; ring]
  change _ = (a - 1)⁻¹ * (((((1 + z) ^ a + (1 - z) ^ a) / 2) ^ v) - 1) -
    a * v / 2 * z ^ 2 - a * v / 2 * _ * z ^ 4
  field_simp [hn]
  ring

end BinaryPair
