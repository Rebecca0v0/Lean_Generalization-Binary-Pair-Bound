import BinaryPair.Basic
import Mathlib.Data.Rat.Floor

/-!
# Sound rational interval arithmetic

All endpoints and all rounding operations are executable rational arithmetic.
The inclusion proofs below are ordinary Lean proofs over the real numbers.
Rounding is outward to a dyadic grid; no floating-point implementation is
trusted. An evaluator can check its rational side conditions with `decide`.
-/
namespace BinaryPair.Certificate

structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Interval

def Mem (I : Interval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)
def Contains (I : Interval) (q : ℚ) : Prop := I.lo ≤ q ∧ q ≤ I.hi
def Subset (I J : Interval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
def AvoidsZero (I : Interval) : Prop := 0 < I.lo ∨ I.hi < 0

instance (I : Interval) (q : ℚ) : Decidable (I.Contains q) := inferInstanceAs
  (Decidable (I.lo ≤ q ∧ q ≤ I.hi))
instance (I J : Interval) : Decidable (I.Subset J) := inferInstanceAs
  (Decidable (J.lo ≤ I.lo ∧ I.hi ≤ J.hi))
instance (I : Interval) : Decidable I.AvoidsZero := inferInstanceAs
  (Decidable (0 < I.lo ∨ I.hi < 0))

def point (q : ℚ) : Interval := ⟨q, q⟩
def add (I J : Interval) : Interval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : Interval) : Interval := ⟨-I.hi, -I.lo⟩
def sub (I J : Interval) : Interval := I.add J.neg
def mul (I J : Interval) : Interval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩
def recip (I : Interval) : Interval := ⟨1 / I.hi, 1 / I.lo⟩
def div (I J : Interval) : Interval := I.mul J.recip

/-- Natural powers are implemented by interval products. This is exact for
nonnegative intervals and conservative for intervals crossing zero. -/
def pow (I : Interval) : ℕ → Interval
  | 0 => point 1
  | n + 1 => (I.pow n).mul I

lemma mem_point (q : ℚ) : (point q).Mem (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma mem_of_contains {I : Interval} {q : ℚ} (h : I.Contains q) : I.Mem (q : ℝ) := by
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

lemma mem_widen {I J : Interval} {x : ℝ} (hx : I.Mem x) (h : I.Subset J) :
    J.Mem x := by
  have hl : (J.lo : ℝ) ≤ I.lo := by exact_mod_cast h.1
  have hu : (I.hi : ℝ) ≤ J.hi := by exact_mod_cast h.2
  exact ⟨hl.trans hx.1, hx.2.trans hu⟩

lemma mem_add {I J : Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  change ((I.lo + J.lo : ℚ) : ℝ) ≤ x + y ∧ x + y ≤ ((I.hi + J.hi : ℚ) : ℝ)
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma mem_neg {I : Interval} {x : ℝ} (hx : I.Mem x) : I.neg.Mem (-x) := by
  change ((-I.hi : ℚ) : ℝ) ≤ -x ∧ -x ≤ ((-I.lo : ℚ) : ℝ)
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma mem_sub {I J : Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  simpa only [sub_eq_add_neg] using mem_add hx (mem_neg hy)

private lemma fixed_mul_bounds {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans (le_max_left _ _)⟩

private lemma mul_between_corners {a b c d x y L U : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hlac : L ≤ a * c) (hlad : L ≤ a * d)
    (hlbc : L ≤ b * c) (hlbd : L ≤ b * d)
    (huac : a * c ≤ U) (huad : a * d ≤ U)
    (hubc : b * c ≤ U) (hubd : b * d ≤ U) :
    L ≤ x * y ∧ x * y ≤ U := by
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    simpa only [mul_comm] using fixed_mul_bounds hy a
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    simpa only [mul_comm] using fixed_mul_bounds hy b
  have hxy := fixed_mul_bounds hx y
  exact ⟨(le_min ((le_min hlac hlad).trans ha.1)
      ((le_min hlbc hlbd).trans hb.1)).trans hxy.1,
    hxy.2.trans (max_le (ha.2.trans (max_le huac huad))
      (hb.2.trans (max_le hubc hubd)))⟩

lemma mem_mul {I J : Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  apply mul_between_corners hx hy
  · exact_mod_cast ((min_le_left _ _).trans (min_le_left _ _) :
      (I.mul J).lo ≤ I.lo * J.lo)
  · exact_mod_cast ((min_le_left _ _).trans (min_le_right _ _) :
      (I.mul J).lo ≤ I.lo * J.hi)
  · exact_mod_cast ((min_le_right _ _).trans (min_le_left _ _) :
      (I.mul J).lo ≤ I.hi * J.lo)
  · exact_mod_cast ((min_le_right _ _).trans (min_le_right _ _) :
      (I.mul J).lo ≤ I.hi * J.hi)
  · exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _) :
      I.lo * J.lo ≤ (I.mul J).hi)
  · exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _) :
      I.lo * J.hi ≤ (I.mul J).hi)
  · exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _) :
      I.hi * J.lo ≤ (I.mul J).hi)
  · exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _) :
      I.hi * J.hi ≤ (I.mul J).hi)

lemma ne_zero_of_mem {I : Interval} {x : ℝ} (hx : I.Mem x)
    (hI : I.AvoidsZero) : x ≠ 0 := by
  rcases hI with hI | hI
  · have hl : (0 : ℝ) < I.lo := by exact_mod_cast hI
    exact ne_of_gt (hl.trans_le hx.1)
  · have hu : (I.hi : ℝ) < 0 := by exact_mod_cast hI
    exact ne_of_lt (hx.2.trans_lt hu)

lemma mem_recip {I : Interval} {x : ℝ} (hx : I.Mem x)
    (hI : I.AvoidsZero) : I.recip.Mem (1 / x) := by
  change ((1 / I.hi : ℚ) : ℝ) ≤ 1 / x ∧ 1 / x ≤ ((1 / I.lo : ℚ) : ℝ)
  push_cast
  rcases hI with hI | hI
  · have hl : (0 : ℝ) < I.lo := by exact_mod_cast hI
    exact ⟨one_div_le_one_div_of_le (hl.trans_le hx.1) hx.2,
      one_div_le_one_div_of_le hl hx.1⟩
  · have hu : (I.hi : ℝ) < 0 := by exact_mod_cast hI
    constructor
    · have h := one_div_le_one_div_of_le (neg_pos.mpr hu) (neg_le_neg hx.2)
      simpa only [div_neg, neg_le_neg_iff] using h
    · have h := one_div_le_one_div_of_le (neg_pos.mpr (hx.2.trans_lt hu))
        (neg_le_neg hx.1)
      simpa only [div_neg, neg_le_neg_iff] using h

lemma mem_div {I J : Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y)
    (hJ : J.AvoidsZero) : (I.div J).Mem (x / y) := by
  simpa only [div_eq_mul_inv, one_mul] using mem_mul hx (mem_recip hy hJ)

lemma mem_pow {I : Interval} {x : ℝ} (hx : I.Mem x) (n : ℕ) :
    (I.pow n).Mem (x ^ n) := by
  induction n with
  | zero => simpa only [pow, pow_zero, Rat.cast_one] using mem_point 1
  | succ n ih => simpa only [pow, pow_succ] using mem_mul ih hx

/-- Exact floor rounding on the grid of spacing 2⁻ᵖ. -/
def lower (p : ℕ) (q : ℚ) : ℚ := (⌊q * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p
def upper (p : ℕ) (q : ℚ) : ℚ := -lower p (-q)

lemma lower_le (p : ℕ) (q : ℚ) : lower p q ≤ q := by
  unfold lower
  exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) p)).mpr
    (Int.floor_le (q * (2 : ℚ) ^ p))

lemma le_upper (p : ℕ) (q : ℚ) : q ≤ upper p q := by
  have h := neg_le_neg (lower_le p (-q))
  simpa only [neg_neg, upper] using h

def round (p : ℕ) (I : Interval) : Interval := ⟨lower p I.lo, upper p I.hi⟩

lemma subset_round (p : ℕ) (I : Interval) : I.Subset (I.round p) :=
  ⟨lower_le p I.lo, le_upper p I.hi⟩

lemma mem_round (p : ℕ) {I : Interval} {x : ℝ} (hx : I.Mem x) :
    (I.round p).Mem x := mem_widen hx (subset_round p I)

def rpoint (p : ℕ) (q : ℚ) : Interval := (point q).round p
def radd (p : ℕ) (I J : Interval) : Interval := (I.add J).round p
def rneg (p : ℕ) (I : Interval) : Interval := I.neg.round p
def rsub (p : ℕ) (I J : Interval) : Interval := (I.sub J).round p
def rmul (p : ℕ) (I J : Interval) : Interval := (I.mul J).round p
def rrecip (p : ℕ) (I : Interval) : Interval := I.recip.round p
/-- Matches an evaluator that rounds the reciprocal before multiplication. -/
def rdiv (p : ℕ) (I J : Interval) : Interval := I.rmul p (J.rrecip p)
def rpow (p : ℕ) (I : Interval) (n : ℕ) : Interval := (I.pow n).round p

lemma mem_rpoint (p : ℕ) (q : ℚ) : (rpoint p q).Mem (q : ℝ) :=
  mem_round p (mem_point q)
lemma mem_radd (p : ℕ) {I J : Interval} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (I.radd p J).Mem (x + y) :=
  mem_round p (mem_add hx hy)
lemma mem_rneg (p : ℕ) {I : Interval} {x : ℝ} (hx : I.Mem x) :
    (I.rneg p).Mem (-x) := mem_round p (mem_neg hx)
lemma mem_rsub (p : ℕ) {I J : Interval} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (I.rsub p J).Mem (x - y) :=
  mem_round p (mem_sub hx hy)
lemma mem_rmul (p : ℕ) {I J : Interval} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) : (I.rmul p J).Mem (x * y) :=
  mem_round p (mem_mul hx hy)
lemma mem_rrecip (p : ℕ) {I : Interval} {x : ℝ} (hx : I.Mem x)
    (hI : I.AvoidsZero) : (I.rrecip p).Mem (1 / x) := mem_round p (mem_recip hx hI)
lemma mem_rdiv (p : ℕ) {I J : Interval} {x y : ℝ}
    (hx : I.Mem x) (hy : J.Mem y) (hJ : J.AvoidsZero) :
    (I.rdiv p J).Mem (x / y) := by
  simpa only [div_eq_mul_inv, one_mul] using mem_rmul p hx (mem_rrecip p hy hJ)
lemma mem_rpow (p : ℕ) {I : Interval} {x : ℝ} (hx : I.Mem x) (n : ℕ) :
    (I.rpow p n).Mem (x ^ n) := mem_round p (mem_pow hx n)

/-- A convenient rational test for an absolute bound. -/
def AbsBound (I : Interval) (r : ℚ) : Prop := -r ≤ I.lo ∧ I.hi ≤ r
instance (I : Interval) (r : ℚ) : Decidable (I.AbsBound r) := inferInstanceAs
  (Decidable (-r ≤ I.lo ∧ I.hi ≤ r))

lemma abs_le_of_mem {I : Interval} {x : ℝ} {r : ℚ} (hx : I.Mem x)
    (h : I.AbsBound r) : |x| ≤ (r : ℝ) := by
  apply abs_le.mpr
  have hl : -(r : ℝ) ≤ I.lo := by exact_mod_cast h.1
  have hu : (I.hi : ℝ) ≤ r := by exact_mod_cast h.2
  exact ⟨hl.trans hx.1, hx.2.trans hu⟩

end Interval
end BinaryPair.Certificate
