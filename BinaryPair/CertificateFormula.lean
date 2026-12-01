import BinaryPair.CertificateSpecial
import BinaryPair.Curvature
import BinaryPair.ExcessOrder

/-!
# Actual functions evaluated by the interval certificate

The direct and removable formulas in the rational verifier are connected here
to the manuscript's actual Φ family. All differentiation is ordinary real
calculus; the later interval layer only has to enclose these expressions.
-/
namespace BinaryPair.Certificate
noncomputable section
open Filter
open scoped Topology

def powerSum (a x : ℝ) : ℝ :=
  Real.exp (a * Real.log x) + Real.exp (a * Real.log (1 - x))

def powerSumPrime (a x : ℝ) : ℝ :=
  Real.exp (a * Real.log x) * Real.log x +
    Real.exp (a * Real.log (1 - x)) * Real.log (1 - x)

def meanLog (a x : ℝ) : ℝ := powerSumPrime a x / powerSum a x

def directExponent (a : ℝ) : ℝ := Real.log a / (Real.log 2 * (a - 1))

def directExponentPrime (a : ℝ) : ℝ :=
  ((a - 1) / a - Real.log a) / (Real.log 2 * (a - 1) ^ 2)

def directPower (a x : ℝ) : ℝ :=
  Real.exp (directExponent a * Real.log (powerSum a x))

def psiDirect (a x : ℝ) : ℝ := -a / (a - 1) * (directPower a x - 1)

def psiDirectPrime (a x : ℝ) : ℝ :=
  (directPower a x * (1 -
    (((a - 1) - a * Real.log a) * Real.log (powerSum a x) /
      (Real.log 2 * (a - 1)) + a * Real.log a * meanLog a x / Real.log 2)) - 1) /
    (a - 1) ^ 2

lemma powerSum_pos (a x : ℝ) : 0 < powerSum a x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

lemma powerSum_eq_renyiSum (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    powerSum a x = renyiSum a x := by
  simp only [powerSum, renyiSum, Real.rpow_def_of_pos hx.1,
    Real.rpow_def_of_pos (sub_pos.mpr hx.2), mul_comm]

lemma directExponent_eq_renyiExponent (a : ℝ) :
    directExponent a = renyiExponent a := by
  simp only [directExponent, renyiExponent, div_div]

lemma directPower_eq_rpow (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    directPower a x = Real.rpow (renyiSum a x) (renyiExponent a) := by
  rw [directPower, powerSum_eq_renyiSum a hx, directExponent_eq_renyiExponent,
    Real.rpow_def_of_pos (renyiSum_pos a hx), mul_comm]

/-- The nonsingular formula is exactly the complement of Φ. -/
theorem psiDirect_eq_complement {a x : ℝ} (ha : a ≠ 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : psiDirect a x = 1 - phi a x := by
  rw [phi_of_ne_one a ha, psiDirect, directPower_eq_rpow a hx]
  ring

lemma hasDerivAt_powerSum (a x : ℝ) :
    HasDerivAt (fun b => powerSum b x) (powerSumPrime a x) a := by
  have hx := ((hasDerivAt_id a).mul_const (Real.log x)).exp
  have hy := ((hasDerivAt_id a).mul_const (Real.log (1 - x))).exp
  convert hx.add hy using 1 <;> simp only [powerSum, powerSumPrime] <;> ring

lemma hasDerivAt_directExponent {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    HasDerivAt directExponent (directExponentPrime a) a := by
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hu : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have h := ((Real.hasDerivAt_log (ne_of_gt ha)).div_const (Real.log 2)).div
    ((hasDerivAt_id a).sub_const 1) hu
  convert h using 1 <;> simp only [directExponent, directExponentPrime, div_div] <;>
    field_simp [hlog, hu, ne_of_gt ha] <;> ring

lemma hasDerivAt_directPower {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (x : ℝ) :
    HasDerivAt (fun b => directPower b x)
      (directPower a x * (directExponentPrime a * Real.log (powerSum a x) +
        directExponent a * meanLog a x)) a := by
  have hs := (hasDerivAt_powerSum a x).log (ne_of_gt (powerSum_pos a x))
  have h := ((hasDerivAt_directExponent ha ha1).mul hs).exp
  convert h using 1 <;> simp only [directPower, meanLog] <;> ring

/-- Parameter differentiation of the direct expression, with precisely the
same cancellation as `psi_direct(..., derivative=True)` in the verifier. -/
theorem hasDerivAt_psiDirect {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (x : ℝ) :
    HasDerivAt (fun b => psiDirect b x) (psiDirectPrime a x) a := by
  have hu : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h := (((hasDerivAt_id a).neg).div ((hasDerivAt_id a).sub_const 1) hu).mul
    ((hasDerivAt_directPower ha ha1 x).sub_const 1)
  convert h using 1 <;> simp only [psiDirect, psiDirectPrime,
    directExponent, directExponentPrime] <;>
    field_simp [hu, hlog, ne_of_gt ha] <;> ring

/-- The direct certificate derivative is the derivative of the actual family. -/
theorem hasDerivAt_complement_direct {a x : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b => 1 - phi b x) (psiDirectPrime a x) a := by
  apply (hasDerivAt_psiDirect ha ha1 x).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds ha1] with b hb
  exact (psiDirect_eq_complement hb hx).symm

def regularT (a x : ℝ) : ℝ :=
  x * Real.log x * exprel ((a - 1) * Real.log x) +
    (1 - x) * Real.log (1 - x) * exprel ((a - 1) * Real.log (1 - x))

def regularTPrime (a x : ℝ) : ℝ :=
  x * (Real.log x) ^ 2 * exprelPrime ((a - 1) * Real.log x) +
    (1 - x) * (Real.log (1 - x)) ^ 2 * exprelPrime ((a - 1) * Real.log (1 - x))

def regularV (a x : ℝ) : ℝ :=
  log1prel (a - 1) * regularT a x * log1prel ((a - 1) * regularT a x) / Real.log 2

def regularVPrime (a x : ℝ) : ℝ :=
  (log1prelPrime (a - 1) * regularT a x * log1prel ((a - 1) * regularT a x) +
    log1prel (a - 1) * regularTPrime a x * log1prel ((a - 1) * regularT a x) +
    log1prel (a - 1) * regularT a x * log1prelPrime ((a - 1) * regularT a x) *
      (regularT a x + (a - 1) * regularTPrime a x)) / Real.log 2

def psiRegular (a x : ℝ) : ℝ :=
  -((1 + (a - 1)) * regularV a x * exprel ((a - 1) * regularV a x))

def psiRegularPrime (a x : ℝ) : ℝ :=
  -(regularV a x + (1 + (a - 1)) * regularVPrime a x) *
      exprel ((a - 1) * regularV a x) -
    (1 + (a - 1)) * regularV a x * exprelPrime ((a - 1) * regularV a x) *
      (regularV a x + (a - 1) * regularVPrime a x)

/-- The first cancellation removes the zero of the power sum at a=1. -/
lemma mul_regularT {a x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (a - 1) * regularT a x = powerSum a x - 1 := by
  have hxexp : x * Real.exp ((a - 1) * Real.log x) = Real.exp (a * Real.log x) := by
    calc
      _ = Real.exp (Real.log x) * Real.exp ((a - 1) * Real.log x) := by
        rw [Real.exp_log hx.1]
      _ = Real.exp (Real.log x + (a - 1) * Real.log x) := (Real.exp_add _ _).symm
      _ = _ := by congr 1 <;> ring
  have hyexp : (1 - x) * Real.exp ((a - 1) * Real.log (1 - x)) =
      Real.exp (a * Real.log (1 - x)) := by
    calc
      _ = Real.exp (Real.log (1 - x)) * Real.exp ((a - 1) * Real.log (1 - x)) := by
        rw [Real.exp_log (sub_pos.mpr hx.2)]
      _ = Real.exp (Real.log (1 - x) + (a - 1) * Real.log (1 - x)) :=
        (Real.exp_add _ _).symm
      _ = _ := by congr 1 <;> ring
  calc
    _ = x * (((a - 1) * Real.log x) * exprel ((a - 1) * Real.log x)) +
        (1 - x) * (((a - 1) * Real.log (1 - x)) *
          exprel ((a - 1) * Real.log (1 - x))) := by unfold regularT; ring
    _ = x * (Real.exp ((a - 1) * Real.log x) - 1) +
        (1 - x) * (Real.exp ((a - 1) * Real.log (1 - x)) - 1) := by
      rw [mul_exprel, mul_exprel]
    _ = powerSum a x - 1 := by unfold powerSum; nlinarith [hxexp, hyexp]

lemma powerSum_lt_two {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    powerSum a x < 2 := by
  have hxexp : Real.exp (a * Real.log x) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha (Real.log_neg hx.1 hx.2))
  have hyexp : Real.exp (a * Real.log (1 - x)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha
      (Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])))
  unfold powerSum
  linarith

lemma regular_u_abs_lt_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2) : |a - 1| < 1 :=
  abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma regular_uT_abs_lt_one {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |(a - 1) * regularT a x| < 1 := by
  rw [mul_regularT hx]
  exact abs_lt.mpr ⟨by linarith [powerSum_pos a x],
    by linarith [powerSum_lt_two ha hx]⟩

/-- The second cancellation turns the regular exponent into the direct one. -/
lemma mul_regularV {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2) (ha1 : a ≠ 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (a - 1) * regularV a x = directExponent a * Real.log (powerSum a x) := by
  have hu : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hlogu : log1prel (a - 1) = Real.log a / (a - 1) := by
    apply (eq_div_iff hu).mpr
    have h := mul_log1prel (regular_u_abs_lt_one ha)
    simpa only [show 1 + (a - 1) = a by ring, mul_comm] using h
  have hlogut : ((a - 1) * regularT a x) * log1prel ((a - 1) * regularT a x) =
      Real.log (powerSum a x) := by
    have h := mul_log1prel (regular_uT_abs_lt_one ha.1 hx)
    simpa only [mul_regularT hx,
      show 1 + (powerSum a x - 1) = powerSum a x by ring] using h
  calc
    _ = log1prel (a - 1) *
        (((a - 1) * regularT a x) * log1prel ((a - 1) * regularT a x)) /
          Real.log 2 := by unfold regularV; ring
    _ = log1prel (a - 1) * Real.log (powerSum a x) / Real.log 2 := by rw [hlogut]
    _ = directExponent a * Real.log (powerSum a x) := by
      rw [hlogu]
      unfold directExponent
      ring

/-- This equality includes the actual Shannon branch at a=1. -/
theorem psiRegular_eq_complement {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : psiRegular a x = 1 - phi a x := by
  by_cases ha1 : a = 1
  · subst a
    simp only [psiRegular, regularV, regularT, sub_self, zero_mul, exprel_zero,
      log1prel_zero, one_mul, mul_one, add_zero, phi_one, binaryEntropy]
    ring
  · rw [← psiDirect_eq_complement ha1 hx]
    have hu : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    calc
      _ = -a / (a - 1) *
          (((a - 1) * regularV a x) * exprel ((a - 1) * regularV a x)) := by
        unfold psiRegular
        field_simp [hu] <;> ring
      _ = -a / (a - 1) * (Real.exp ((a - 1) * regularV a x) - 1) := by
        rw [mul_exprel]
      _ = psiDirect a x := by rw [mul_regularV ha ha1 hx]; rfl

lemma hasDerivAt_regularT (a x : ℝ) :
    HasDerivAt (fun b => regularT b x) (regularTPrime a x) a := by
  have hu := (hasDerivAt_id a).sub_const 1
  have hx := (hasDerivAt_exprel ((a - 1) * Real.log x)).comp a
    (hu.mul_const (Real.log x))
  have hy := (hasDerivAt_exprel ((a - 1) * Real.log (1 - x))).comp a
    (hu.mul_const (Real.log (1 - x)))
  have h := (hx.const_mul (x * Real.log x)).add
    (hy.const_mul ((1 - x) * Real.log (1 - x)))
  convert h using 1 <;> simp only [regularT, regularTPrime] <;> ring

lemma hasDerivAt_regularV {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b => regularV b x) (regularVPrime a x) a := by
  have hu := (hasDerivAt_id a).sub_const 1
  have ht := hasDerivAt_regularT a x
  have hlu := (hasDerivAt_log1prel (regular_u_abs_lt_one ha)).comp a hu
  have hlut := (hasDerivAt_log1prel (regular_uT_abs_lt_one ha.1 hx)).comp a (hu.mul ht)
  have h := ((hlu.mul ht).mul hlut).div_const (Real.log 2)
  convert h using 1 <;> simp only [regularV, regularVPrime] <;> ring

/-- The derivative evaluated by the regular branch of the verifier. -/
theorem hasDerivAt_psiRegular {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b => psiRegular b x) (psiRegularPrime a x) a := by
  have hu := (hasDerivAt_id a).sub_const 1
  have hv := hasDerivAt_regularV ha hx
  have he := (hasDerivAt_exprel ((a - 1) * regularV a x)).comp a (hu.mul hv)
  have h := ((((hasDerivAt_const a (1 : ℝ)).add hu).mul hv).mul he).neg
  convert h using 1 <;> simp only [psiRegular, psiRegularPrime] <;> ring

/-- The regular derivative is the derivative of Φ through its removable
parameter, with no one-point differentiation assumption. -/
theorem hasDerivAt_complement_regular {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun b => 1 - phi b x) (psiRegularPrime a x) a := by
  apply (hasDerivAt_psiRegular ha hx).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
  exact (psiRegular_eq_complement hb hx).symm

def excessDirect (a : ℝ) : ℝ :=
  psiDirect a counterexampleP - (1 / Real.sqrt 2) * psiDirect a counterexampleR

def excessDirectPrime (a : ℝ) : ℝ :=
  psiDirectPrime a counterexampleP -
    (1 / Real.sqrt 2) * psiDirectPrime a counterexampleR

def excessRegular (a : ℝ) : ℝ :=
  psiRegular a counterexampleP - (1 / Real.sqrt 2) * psiRegular a counterexampleR

def excessRegularPrime (a : ℝ) : ℝ :=
  psiRegularPrime a counterexampleP -
    (1 / Real.sqrt 2) * psiRegularPrime a counterexampleR

private lemma counterexampleP_interior : counterexampleP ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨counterexampleP_mem.1, by linarith [counterexampleP_mem.2, counterexampleR_mem.2]⟩

private lemma counterexampleR_interior : counterexampleR ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨counterexampleR_mem.1, by linarith [counterexampleR_mem.2]⟩

theorem excessDirect_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    excessDirect a = counterexampleExcess a := by
  rw [excessDirect, psiDirect_eq_complement ha1 counterexampleP_interior,
    psiDirect_eq_complement ha1 counterexampleR_interior,
    counterexampleExcess_complement ha]

theorem hasDerivAt_counterexampleExcess_direct {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    HasDerivAt counterexampleExcess (excessDirectPrime a) a := by
  have h := (hasDerivAt_complement_direct ha ha1 counterexampleP_interior).sub
    ((hasDerivAt_complement_direct ha ha1 counterexampleR_interior).const_mul
      (1 / Real.sqrt 2))
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with b hb
  exact counterexampleExcess_complement hb

theorem excessRegular_eq {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 2) :
    excessRegular a = counterexampleExcess a := by
  rw [excessRegular, psiRegular_eq_complement ha counterexampleP_interior,
    psiRegular_eq_complement ha counterexampleR_interior,
    counterexampleExcess_complement ha.1]

/-- The regular formula differentiates the actual excess at every point
needed by the certificate's middle block, including exactly a=1. -/
theorem hasDerivAt_counterexampleExcess_regular {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt counterexampleExcess (excessRegularPrime a) a := by
  have h := (hasDerivAt_complement_regular ha counterexampleP_interior).sub
    ((hasDerivAt_complement_regular ha counterexampleR_interior).const_mul
      (1 / Real.sqrt 2))
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha.1] with b hb
  exact counterexampleExcess_complement hb

/-- Pointwise selector matching the three initial blocks of the rational
certificate. Its value is an actual derivative, not an additional hypothesis. -/
def certificateDerivative (a : ℝ) : ℝ :=
  if a ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) then excessRegularPrime a else excessDirectPrime a

theorem hasDerivAt_counterexampleExcess {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2) :
    HasDerivAt counterexampleExcess (certificateDerivative a) a := by
  unfold certificateDerivative
  split_ifs with hreg
  · exact hasDerivAt_counterexampleExcess_regular
      ⟨by linarith [hreg.1], by linarith [hreg.2]⟩
  · apply hasDerivAt_counterexampleExcess_direct (by linarith [ha.1])
    intro heq
    apply hreg
    rw [heq]
    constructor <;> norm_num

theorem deriv_counterexampleExcess {a : ℝ}
    (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2) :
    deriv counterexampleExcess a = certificateDerivative a :=
  (hasDerivAt_counterexampleExcess ha).deriv

end
end BinaryPair.Certificate
