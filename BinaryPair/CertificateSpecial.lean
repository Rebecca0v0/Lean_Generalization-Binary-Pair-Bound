import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relative exponential and logarithm series

The certificate uses the continuous extensions of `(exp z - 1) / z` and
`log (1 + z) / z`. Their series and derivative series have coefficient
magnitudes at most one. A common geometric tail therefore suffices for all
four functions on `|z| ≤ 1/2`.
-/
namespace BinaryPair.Certificate
open Filter Finset
open scoped Topology Nat

inductive RelativeKind
  | expRel | expRelPrime | logRel | logRelPrime
  deriving DecidableEq, Repr

/-- Exact rational coefficients, also used by the executable interval evaluator. -/
def relativeCoeff : RelativeKind → ℕ → ℚ
  | .expRel, n => 1 / ((n + 1).factorial : ℚ)
  | .expRelPrime, n => ((n : ℚ) + 1) / ((n + 2).factorial : ℚ)
  | .logRel, n => (-1 : ℚ) ^ n / ((n : ℚ) + 1)
  | .logRelPrime, n => (-1 : ℚ) ^ (n + 1) * ((n : ℚ) + 1) / ((n : ℚ) + 2)

noncomputable section

def powerSeries (c : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, c n * z ^ n

def relativeFunction (kind : RelativeKind) (z : ℝ) : ℝ :=
  powerSeries (fun n => (relativeCoeff kind n : ℝ)) z

def exprel := relativeFunction .expRel
def exprelPrime := relativeFunction .expRelPrime
def log1prel := relativeFunction .logRel
def log1prelPrime := relativeFunction .logRelPrime

@[simp] theorem powerSeries_zero (c : ℕ → ℝ) : powerSeries c 0 = c 0 := by
  unfold powerSeries
  calc
    (∑' n, c n * (0 : ℝ) ^ n) = c 0 * (0 : ℝ) ^ 0 :=
      tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])
    _ = c 0 := by simp

@[simp] theorem exprel_zero : exprel 0 = 1 := by
  simp [exprel, relativeFunction, relativeCoeff]

@[simp] theorem log1prel_zero : log1prel 0 = 1 := by
  simp [log1prel, relativeFunction, relativeCoeff]

@[simp] theorem exprelPrime_zero : exprelPrime 0 = 1 / 2 := by
  norm_num [exprelPrime, relativeFunction, relativeCoeff]

@[simp] theorem log1prelPrime_zero : log1prelPrime 0 = -(1 / 2) := by
  norm_num [log1prelPrime, relativeFunction, relativeCoeff]

private lemma factorial_cast_pos (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

private lemma expRel_coeff_factorial (n : ℕ) :
    |(relativeCoeff .expRel n : ℝ)| ≤ 1 / (n.factorial : ℝ) := by
  have hpos := factorial_cast_pos (n + 1)
  simp only [relativeCoeff, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [abs_of_pos (div_pos zero_lt_one hpos)]
  apply one_div_le_one_div_of_le (factorial_cast_pos n)
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

private lemma expRelPrime_coeff_factorial (n : ℕ) :
    |(relativeCoeff .expRelPrime n : ℝ)| ≤ 1 / (n.factorial : ℝ) := by
  have hpos := factorial_cast_pos (n + 2)
  simp only [relativeCoeff, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
  rw [abs_of_pos (div_pos (by positivity) hpos)]
  apply (div_le_div_iff₀ hpos (factorial_cast_pos n)).mpr
  have hnat := Nat.factorial_le (Nat.le_succ (n + 1))
  have hreal : ((n + 1).factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
    exact_mod_cast hnat
  simpa only [Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_mul]
    using hreal

/-- Uniform coefficient bounds make all four tail estimates independent of
the factorial-growth calculation used by the entire exponential series. -/
theorem relativeCoeff_abs_le_one (kind : RelativeKind) (n : ℕ) :
    |(relativeCoeff kind n : ℝ)| ≤ 1 := by
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have hinv : 1 / (n.factorial : ℝ) ≤ 1 :=
    (div_le_one (factorial_cast_pos n)).mpr hfac
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  cases kind with
  | expRel => exact (expRel_coeff_factorial n).trans hinv
  | expRelPrime => exact (expRelPrime_coeff_factorial n).trans hinv
  | logRel =>
    simp only [relativeCoeff, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hn1]
    apply (div_le_one hn1).mpr
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  | logRelPrime =>
    simp only [relativeCoeff, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast, abs_div, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_pos hn1, abs_of_pos hn2]
    apply (div_le_one hn2).mpr
    linarith

theorem summable_powerSeries_of_abs_lt_one {c : ℕ → ℝ}
    (hc : ∀ n, |c n| ≤ 1) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n => c n * z ^ n) := by
  apply Summable.of_norm_bounded (fun n => |z| ^ n)
    (summable_geometric_of_lt_one (abs_nonneg z) hz)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg z) n)

private theorem summable_factorial_dominated {c : ℕ → ℝ}
    (hc : ∀ n, |c n| ≤ 1 / (n.factorial : ℝ)) (z : ℝ) :
    Summable (fun n => c n * z ^ n) := by
  refine .of_norm_bounded _ (NormedSpace.expSeries_div_summable ℝ |z|) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |c n| * |z| ^ n ≤ (1 / (n.factorial : ℝ)) * |z| ^ n :=
      mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg z) n)
    _ = |z| ^ n / (n.factorial : ℝ) := by ring

/-- A reusable tail estimate for a scalar series with coefficient bound one. -/
theorem powerSeries_tail_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    {z r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : |z| ≤ r) (N : ℕ) :
    |powerSeries c z - ∑ n ∈ Finset.range N, c n * z ^ n| ≤ r ^ N / (1 - r) := by
  have hs := summable_powerSeries_of_abs_lt_one hc (hz.trans_lt hr1)
  have hsplit := hs.sum_add_tsum_nat_add N
  have heq : powerSeries c z - ∑ n ∈ Finset.range N, c n * z ^ n =
      ∑' n, c (n + N) * z ^ (n + N) := by
    unfold powerSeries
    linarith
  rw [heq]
  have hmajor : HasSum (fun n : ℕ => r ^ N * r ^ n) (r ^ N / (1 - r)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ N)
  have htail : ‖∑' n, c (n + N) * z ^ (n + N)‖ ≤ r ^ N / (1 - r) := by
    apply tsum_of_norm_bounded hmajor
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |c (n + N)| * |z| ^ (n + N) ≤ 1 * r ^ (n + N) :=
        mul_le_mul (hc (n + N)) (pow_le_pow_left₀ (abs_nonneg z) hz _)
          (pow_nonneg (abs_nonneg z) _) (by norm_num)
      _ = r ^ N * r ^ n := by rw [one_mul, pow_add]; ring
  simpa only [Real.norm_eq_abs] using htail

/-- The degree-N polynomial has the common rational error radius 2^-N on
the certificate's checked argument range. -/
theorem relativeFunction_error (kind : RelativeKind) (N : ℕ) {z : ℝ}
    (hz : |z| ≤ 1 / 2) :
    |relativeFunction kind z -
      ∑ n ∈ Finset.range (N + 1), (relativeCoeff kind n : ℝ) * z ^ n| ≤
        (((1 / 2 : ℚ) ^ N : ℚ) : ℝ) := by
  have h := powerSeries_tail_le (relativeCoeff_abs_le_one kind)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hz (N + 1)
  have hr : (1 / 2 : ℝ) ^ (N + 1) / (1 - 1 / 2) =
      (((1 / 2 : ℚ) ^ N : ℚ) : ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  simpa only [relativeFunction, hr] using h

private theorem hasDerivAt_powerSeries {c d : ℕ → ℝ}
    (hcoeff : ∀ n, c (n + 1) * ((n : ℝ) + 1) = d n)
    {r z : ℝ} (hr : 0 < r) (hz : |z| < r)
    (hs : ∀ y : ℝ, |y| < r → Summable (fun n => c n * y ^ n))
    (hd : Summable (fun n => |d n| * r ^ n)) :
    HasDerivAt (powerSeries c) (powerSeries d z) z := by
  have hterm : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      HasDerivAt (fun x : ℝ => c (n + 1) * x ^ (n + 1)) (d n * y ^ n) y := by
    intro n y hy
    simpa only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, ← mul_assoc,
      hcoeff] using ((hasDerivAt_id y).pow (n + 1)).const_mul (c (n + 1))
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      ‖d n * y ^ n‖ ≤ |d n| * r ^ n := by
    intro n y hy
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le n) (abs_nonneg (d n))
  have hzero : Summable (fun n : ℕ => c (n + 1) * (0 : ℝ) ^ (n + 1)) := by
    simp [summable_zero]
  have hsum := hasDerivAt_tsum_of_isPreconnected hd isOpen_Ioo isPreconnected_Ioo
    hterm hbound (show (0 : ℝ) ∈ Set.Ioo (-r) r by constructor <;> linarith)
    hzero (abs_lt.mp hz)
  apply (hsum.const_add (c 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with y hy
  simpa only [powerSeries, pow_zero, mul_one] using (hs y (abs_lt.mpr hy)).tsum_eq_zero_add

private theorem expRel_coefficient_derivative (n : ℕ) :
    (relativeCoeff .expRel (n + 1) : ℝ) * ((n : ℝ) + 1) =
      (relativeCoeff .expRelPrime n : ℝ) := by
  norm_num [relativeCoeff, Nat.add_assoc]
  ring

private theorem logRel_coefficient_derivative (n : ℕ) :
    (relativeCoeff .logRel (n + 1) : ℝ) * ((n : ℝ) + 1) =
      (relativeCoeff .logRelPrime n : ℝ) := by
  norm_num [relativeCoeff, Nat.add_assoc]
  ring

/-- The relative exponential is differentiable even at its removable point. -/
theorem hasDerivAt_exprel (z : ℝ) : HasDerivAt exprel (exprelPrime z) z := by
  have hd : Summable (fun n => |(relativeCoeff .expRelPrime n : ℝ)| * (|z| + 1) ^ n) :=
    summable_factorial_dominated
      (c := fun n => |(relativeCoeff .expRelPrime n : ℝ)|)
      (fun n => by simpa only [abs_abs] using expRelPrime_coeff_factorial n) (|z| + 1)
  exact hasDerivAt_powerSeries expRel_coefficient_derivative
    (show 0 < |z| + 1 by positivity) (show |z| < |z| + 1 by linarith)
    (fun y _ => summable_factorial_dominated expRel_coeff_factorial y) hd

/-- The logarithm-relative series and derivative are valid on the entire
open interval of convergence, including zero. -/
theorem hasDerivAt_log1prel {z : ℝ} (hz : |z| < 1) :
    HasDerivAt log1prel (log1prelPrime z) z := by
  let r : ℝ := (|z| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : |z| < r := by dsimp [r]; linarith
  have hd : Summable (fun n => |(relativeCoeff .logRelPrime n : ℝ)| * r ^ n) := by
    apply summable_powerSeries_of_abs_lt_one
      (c := fun n => |(relativeCoeff .logRelPrime n : ℝ)|)
    · intro n
      simpa only [abs_abs] using relativeCoeff_abs_le_one .logRelPrime n
    · rwa [abs_of_pos hr0]
  exact hasDerivAt_powerSeries logRel_coefficient_derivative hr0 hzr
    (fun y hy => summable_powerSeries_of_abs_lt_one
      (relativeCoeff_abs_le_one .logRel) (hy.trans hr1)) hd

private theorem hasSum_real_exp (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ z

/-- The entire relative function agrees with the exponential difference,
without dividing by the possibly zero argument. -/
theorem mul_exprel (z : ℝ) : z * exprel z = Real.exp z - 1 := by
  have htail : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp z - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_real_exp z)
    simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      using h
  have hprod : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℝ))
      (z * exprel z) := by
    apply ((summable_factorial_dominated expRel_coeff_factorial z).hasSum.mul_left z).congr
    intro n
    simp only [relativeCoeff, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, pow_succ]
    ring
  exact hprod.unique htail

/-- The logarithm-relative function agrees with the logarithm difference
on its convergence interval, again retaining the removable point. -/
theorem mul_log1prel {z : ℝ} (hz : |z| < 1) :
    z * log1prel z = Real.log (1 + z) := by
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one
    (x := -z) (by simpa only [abs_neg] using hz)).neg
  have hlog' : HasSum (fun n : ℕ => z * ((relativeCoeff .logRel n : ℝ) * z ^ n))
      (Real.log (1 + z)) := by
    convert hlog using 1
    · ext n
      simp only [relativeCoeff, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
        Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      rw [show -z = (-1 : ℝ) * z by ring, mul_pow, pow_succ, pow_succ]
      ring
    · simp
  have hprod := (summable_powerSeries_of_abs_lt_one
    (relativeCoeff_abs_le_one .logRel) hz).hasSum.mul_left z
  exact hprod.unique hlog'

end
end BinaryPair.Certificate
