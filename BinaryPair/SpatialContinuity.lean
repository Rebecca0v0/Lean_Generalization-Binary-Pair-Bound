import BinaryPair.Functions
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Continuity of the entropy family in its probability argument. -/

namespace BinaryPair

noncomputable def renyiExponent (a : ℝ) : ℝ := (Real.log a / Real.log 2) / (a - 1)

lemma renyiExponent_pos {a : ℝ} (ha0 : 0 < a) (ha : a ≠ 1) :
    0 < renyiExponent a := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold renyiExponent
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos (Real.log_neg ha0 hlt) hl)
      (sub_neg.mpr hlt)
  · exact div_pos (div_pos (Real.log_pos hgt) hl) (sub_pos.mpr hgt)

/-- Continuity includes both deterministic probabilities. At the Shannon
index the factors multiplying the logarithms remove their singularities. -/
theorem phi_continuous_spatial {a : ℝ} (ha0 : 0 < a) : Continuous (phi a) := by
  have hc : Continuous (fun p : ℝ => 1 - p) := continuous_const.sub continuous_id
  by_cases ha1 : a = 1
  · subst a
    have hb : Continuous binaryEntropy :=
      (Real.continuous_mul_log.add (Real.continuous_mul_log.comp hc)).neg.div_const
        (Real.log 2)
    rw [show phi 1 = fun p => 1 - binaryEntropy p from funext phi_one]
    exact continuous_const.sub hb
  have hp := Real.continuous_rpow_const ha0.le
  have hsum : Continuous (fun p : ℝ => p ^ a + (1 - p) ^ a) := hp.add (hp.comp hc)
  have hpow := (Real.continuous_rpow_const (renyiExponent_pos ha0 ha1).le).comp hsum
  unfold phi
  simp only [if_neg ha1, Real.rpow_eq_pow]
  exact continuous_const.sub (continuous_const.mul (hpow.sub continuous_const))

theorem phi_continuousOn_probability {a : ℝ} (ha : 0 < a) :
    ContinuousOn (phi a) (Set.Icc 0 1) :=
  (phi_continuous_spatial ha).continuousOn

end BinaryPair
