import BinaryPair.CertificateInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Checked exponential and logarithm enclosures

The exponential is bounded by mathlib's proved Taylor remainder, followed by
six outward-rounded squarings. Logarithm hints are checked by exponentiating
both proposed endpoints; their source is irrelevant to soundness.
-/
namespace BinaryPair.Certificate
open Finset

def expTaylor (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 32, q ^ i / (i.factorial : ℚ)

def expTaylorError (q : ℚ) : ℚ :=
  |q| ^ 32 * (33 / ((Nat.factorial 32 : ℚ) * 32))

def expSmall (q : ℚ) : Interval :=
  ⟨expTaylor q - expTaylorError q, expTaylor q + expTaylorError q⟩

theorem mem_expSmall {q : ℚ} (hq : |q| ≤ 1) :
    (expSmall q).Mem (Real.exp (q : ℝ)) := by
  have h := Real.exp_bound (x := (q : ℝ)) (n := 32)
    (by exact_mod_cast hq) (by norm_num)
  have h' : |Real.exp (q : ℝ) - (expTaylor q : ℝ)| ≤ (expTaylorError q : ℝ) := by
    norm_num only [expTaylor, expTaylorError, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_abs, Nat.cast_succ, Nat.cast_ofNat] at h ⊢
    exact h
  have hh := abs_le.mp h'
  change ((expTaylor q - expTaylorError q : ℚ) : ℝ) ≤ Real.exp (q : ℝ) ∧
    Real.exp (q : ℝ) ≤ ((expTaylor q + expTaylorError q : ℚ) : ℝ)
  push_cast
  constructor <;> linarith [hh.1, hh.2]

def squareIter : ℕ → Interval → Interval
  | 0, I => I
  | n + 1, I => (squareIter n I).rmul 128 (squareIter n I)

theorem mem_squareIter_exp {I : Interval} {x : ℝ}
    (hx : I.Mem (Real.exp x)) (n : ℕ) :
    (squareIter n I).Mem (Real.exp (((2 : ℕ) ^ n : ℕ) * x)) := by
  induction n with
  | zero => simpa only [squareIter, pow_zero, Nat.cast_one, one_mul] using hx
  | succ n ih =>
    have he : (((2 : ℕ) ^ (n + 1) : ℕ) : ℝ) * x =
        (((2 : ℕ) ^ n : ℕ) : ℝ) * x + (((2 : ℕ) ^ n : ℕ) : ℝ) * x := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he, Real.exp_add]
    exact Interval.mem_rmul 128 ih ih

def expPoint (q : ℚ) : Interval :=
  squareIter 6 ((expSmall (q / 64)).round 128)

theorem mem_expPoint {q : ℚ} (hq : |q| ≤ 8) :
    (expPoint q).Mem (Real.exp (q : ℝ)) := by
  have hsmall : |q / 64| ≤ 1 := by
    rw [abs_div]
    norm_num
    linarith
  have h := mem_squareIter_exp (Interval.mem_round 128 (mem_expSmall hsmall)) 6
  have he : (((2 : ℕ) ^ 6 : ℕ) : ℝ) * ((q / 64 : ℚ) : ℝ) = (q : ℝ) := by
    push_cast
    ring
  rw [he] at h
  exact h

def expInterval (I : Interval) : Interval :=
  ⟨(expPoint I.lo).lo, (expPoint I.hi).hi⟩

theorem mem_expInterval {I : Interval} {x : ℝ} (hx : I.Mem x)
    (hlo : |I.lo| ≤ 8) (hhi : |I.hi| ≤ 8) :
    (expInterval I).Mem (Real.exp x) := by
  exact ⟨(mem_expPoint hlo).1.trans (Real.exp_monotone hx.1),
    (Real.exp_monotone hx.2).trans (mem_expPoint hhi).2⟩

/-- Every condition is a decidable inequality between rational numbers.
An inaccurate hint is rejected, irrespective of how it was generated. -/
def LogHintValid (I J : Interval) : Prop :=
  0 < I.lo ∧ |J.lo| ≤ 8 ∧ |J.hi| ≤ 8 ∧
    (expPoint J.lo).hi ≤ I.lo ∧ I.hi ≤ (expPoint J.hi).lo

instance (I J : Interval) : Decidable (LogHintValid I J) :=
  inferInstanceAs (Decidable (0 < I.lo ∧ |J.lo| ≤ 8 ∧ |J.hi| ≤ 8 ∧
    (expPoint J.lo).hi ≤ I.lo ∧ I.hi ≤ (expPoint J.hi).lo))

theorem mem_logHint {I J : Interval} {x : ℝ} (hx : I.Mem x)
    (hvalid : LogHintValid I J) : J.Mem (Real.log x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hvalid.1) hx.1
  have hlo : (expPoint J.lo).hi ≤ (I.lo : ℝ) := by
    exact_mod_cast hvalid.2.2.2.1
  have hhi : (I.hi : ℝ) ≤ (expPoint J.hi).lo := by
    exact_mod_cast hvalid.2.2.2.2
  constructor
  · apply (Real.le_log_iff_exp_le hx0).mpr
    exact (mem_expPoint hvalid.2.1).2.trans (hlo.trans hx.1)
  · apply (Real.log_le_iff_le_exp hx0).mpr
    exact hx.2.trans (hhi.trans (mem_expPoint hvalid.2.2.1).1)

end BinaryPair.Certificate
