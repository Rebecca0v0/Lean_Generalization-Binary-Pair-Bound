import BinaryPair.Basic

/-! Concrete binary channels, including deterministic inputs and zero output masses.
All real divisions use Lean's total convention; posterior values on null events
are set to zero by that convention and never affect an expectation. -/

namespace BinaryPair

structure Pair where
  s : ℝ
  c : ℝ
  d : ℝ
  hs : s ∈ Set.Icc (0 : ℝ) 1
  hc : c ∈ Set.Icc (0 : ℝ) 1
  hd : d ∈ Set.Icc (0 : ℝ) 1

namespace Pair

noncomputable section

def k (B : Pair) : ℝ := 1 - B.c - B.d

def q (B : Pair) : ℝ := B.c + B.k * B.s

def u (B : Pair) : ℝ := B.s * (1 - B.d) / B.q

def v (B : Pair) : ℝ := B.s * B.d / (1 - B.q)

def expect (B : Pair) (f : ℝ → ℝ) : ℝ :=
  B.q * f B.u + (1 - B.q) * f B.v

def entropy (B : Pair) (f : ℝ → ℝ) : ℝ := B.expect f - f B.s

def independent (B : Pair) : Prop := B.s = 0 ∨ B.s = 1 ∨ B.k = 0

def dsbs (B : Pair) : Prop := B.s = 1 / 2 ∧ B.c = B.d

def eta (B : Pair) : ℝ :=
  (Real.sqrt ((1 - B.c) * (1 - B.d)) - Real.sqrt (B.c * B.d)) ^ 2

def variance (B : Pair) : ℝ := B.expect (fun p => (p - B.s) ^ 2)

lemma q_eq (B : Pair) : B.q = (1 - B.s) * B.c + B.s * (1 - B.d) := by
  unfold q k
  ring

lemma one_sub_q_eq (B : Pair) :
    1 - B.q = (1 - B.s) * (1 - B.c) + B.s * B.d := by
  unfold q k
  ring

lemma q_mem (B : Pair) : B.q ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [q_eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr B.hs.2) B.hc.1)
      (mul_nonneg B.hs.1 (sub_nonneg.mpr B.hd.2))
  · have h : 0 ≤ 1 - B.q := by
      rw [one_sub_q_eq]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr B.hs.2) (sub_nonneg.mpr B.hc.2))
        (mul_nonneg B.hs.1 B.hd.1)
    linarith

lemma numerator_u_nonneg (B : Pair) : 0 ≤ B.s * (1 - B.d) :=
  mul_nonneg B.hs.1 (sub_nonneg.mpr B.hd.2)

lemma numerator_v_nonneg (B : Pair) : 0 ≤ B.s * B.d :=
  mul_nonneg B.hs.1 B.hd.1

lemma numerator_u_le (B : Pair) : B.s * (1 - B.d) ≤ B.q := by
  rw [q_eq]
  have := mul_nonneg (sub_nonneg.mpr B.hs.2) B.hc.1
  linarith

lemma numerator_v_le (B : Pair) : B.s * B.d ≤ 1 - B.q := by
  rw [one_sub_q_eq]
  have := mul_nonneg (sub_nonneg.mpr B.hs.2) (sub_nonneg.mpr B.hc.2)
  linarith

lemma u_mem (B : Pair) : B.u ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hq : B.q = 0
  · simp [u, hq]
  · have hpos : 0 < B.q := lt_of_le_of_ne B.q_mem.1 (Ne.symm hq)
    constructor
    · exact div_nonneg B.numerator_u_nonneg B.q_mem.1
    · exact (div_le_one hpos).mpr B.numerator_u_le

lemma v_mem (B : Pair) : B.v ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hq : 1 - B.q = 0
  · simp [v, hq]
  · have hn : 0 ≤ 1 - B.q := sub_nonneg.mpr B.q_mem.2
    have hpos : 0 < 1 - B.q := lt_of_le_of_ne hn (Ne.symm hq)
    constructor
    · exact div_nonneg B.numerator_v_nonneg hn
    · exact (div_le_one hpos).mpr B.numerator_v_le

lemma weighted_u (B : Pair) : B.q * B.u = B.s * (1 - B.d) := by
  by_cases hq : B.q = 0
  · have hnum := B.numerator_u_le
    have hn := B.numerator_u_nonneg
    rw [hq] at hnum
    simp only [hq, zero_mul]
    linarith
  · unfold u
    field_simp [hq] <;> ring

lemma weighted_v (B : Pair) : (1 - B.q) * B.v = B.s * B.d := by
  by_cases hq : 1 - B.q = 0
  · have hnum := B.numerator_v_le
    have hn := B.numerator_v_nonneg
    rw [hq] at hnum
    simp only [hq, zero_mul]
    linarith
  · unfold v
    field_simp [hq] <;> ring

lemma weighted_one_sub_u (B : Pair) : B.q * (1 - B.u) = (1 - B.s) * B.c := by
  have := B.weighted_u
  rw [q_eq] at *
  nlinarith

lemma weighted_one_sub_v (B : Pair) :
    (1 - B.q) * (1 - B.v) = (1 - B.s) * (1 - B.c) := by
  have := B.weighted_v
  have := B.one_sub_q_eq
  nlinarith

lemma posterior_mean (B : Pair) : B.expect id = B.s := by
  unfold expect
  simp only [id_eq]
  rw [weighted_u, weighted_v]
  ring

lemma expect_const (B : Pair) (a : ℝ) : B.expect (fun _ => a) = a := by
  unfold expect
  ring

lemma expect_congr (B : Pair) {f g : ℝ → ℝ}
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, f p = g p) : B.expect f = B.expect g := by
  unfold expect
  rw [h B.u B.u_mem, h B.v B.v_mem]

lemma entropy_congr (B : Pair) {f g : ℝ → ℝ}
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, f p = g p) : B.entropy f = B.entropy g := by
  unfold entropy
  rw [B.expect_congr h, h B.s B.hs]

lemma variance_eq_second_moment (B : Pair) :
    B.variance = B.expect (fun p => p ^ 2) - B.s ^ 2 := by
  have hm := B.posterior_mean
  unfold expect at hm
  simp only [id_eq] at hm
  unfold variance expect
  linear_combination -2 * B.s * hm

lemma quadratic_entropy (B : Pair) :
    B.entropy (fun p => (2 * p - 1) ^ 2) = 4 * B.variance := by
  have hm := B.posterior_mean
  unfold expect at hm
  simp only [id_eq] at hm
  unfold entropy expect variance
  unfold expect
  linear_combination (8 * B.s - 4) * hm

lemma entropy_one_sub (B : Pair) (f : ℝ → ℝ) :
    B.entropy (fun p => 1 - f p) = f B.s - B.expect f := by
  unfold entropy expect
  ring

lemma weighted_center_u (B : Pair) :
    B.q * (B.u - B.s) = B.s * (1 - B.s) * B.k := by
  have hu := B.weighted_u
  unfold q k at *
  linear_combination hu

lemma weighted_center_v (B : Pair) :
    (1 - B.q) * (B.v - B.s) = -(B.s * (1 - B.s) * B.k) := by
  have hv := B.weighted_v
  unfold q k at *
  linear_combination hv

private lemma weighted_square (w z : ℝ) : w * z ^ 2 = (w * z) ^ 2 / w := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [hw]
    <;> ring

/-- Equation (7), divided by four. Total division makes the expression valid
also when the output is deterministic. -/
theorem variance_rational (B : Pair) :
    B.variance = B.s ^ 2 * (1 - B.s) ^ 2 * B.k ^ 2 / (B.q * (1 - B.q)) := by
  have hdec : B.variance = (B.s * (1 - B.s) * B.k) ^ 2 / B.q +
      (B.s * (1 - B.s) * B.k) ^ 2 / (1 - B.q) := by
    unfold variance expect
    rw [weighted_square B.q, weighted_square (1 - B.q),
      B.weighted_center_u, B.weighted_center_v]
    ring
  rw [hdec]
  by_cases hq : B.q = 0
  · have hr : B.s * (1 - B.s) * B.k = 0 := by
      have := B.weighted_center_u
      rw [hq, zero_mul] at this
      exact this.symm
    have hr2 : B.s ^ 2 * (1 - B.s) ^ 2 * B.k ^ 2 = 0 := by
      calc
        _ = (B.s * (1 - B.s) * B.k) ^ 2 := by ring
        _ = 0 := by rw [hr]; norm_num
    rw [hr, hr2, hq]
    norm_num
  · by_cases hq' : 1 - B.q = 0
    · have hr : B.s * (1 - B.s) * B.k = 0 := by
        have := B.weighted_center_v
        rw [hq', zero_mul] at this
        linarith
      have hr2 : B.s ^ 2 * (1 - B.s) ^ 2 * B.k ^ 2 = 0 := by
        calc
          _ = (B.s * (1 - B.s) * B.k) ^ 2 := by ring
          _ = 0 := by rw [hr]; norm_num
      rw [hr, hr2]
      simp
    · field_simp [hq, hq']
      <;> ring

/-- Independence makes every posterior entropy vanish, without assumptions on f. -/
theorem entropy_independent (B : Pair) (h : B.independent) (f : ℝ → ℝ) :
    B.entropy f = 0 := by
  have hr : B.s * (1 - B.s) * B.k = 0 := by
    rcases h with hs | hs | hk
    · simp [hs]
    · simp [hs]
    · simp [hk]
  have hu : B.q ≠ 0 → B.u = B.s := by
    intro hq
    have hc := B.weighted_center_u
    rw [hr] at hc
    have := (mul_eq_zero.mp hc).resolve_left hq
    linarith
  have hv : 1 - B.q ≠ 0 → B.v = B.s := by
    intro hq
    have hc := B.weighted_center_v
    rw [hr, neg_zero] at hc
    have := (mul_eq_zero.mp hc).resolve_left hq
    linarith
  unfold entropy expect
  by_cases hq : B.q = 0
  · have hq' : 1 - B.q ≠ 0 := by rw [hq]; norm_num
    rw [hv hq', hq]
    ring
  · by_cases hq' : 1 - B.q = 0
    · rw [hu hq, hq']
      have : B.q = 1 := by linarith
      rw [this]
      ring
    · rw [hu hq, hv hq']
      ring

lemma dsbs_q (B : Pair) (h : B.dsbs) : B.q = 1 / 2 := by
  rcases h with ⟨hs, hcd⟩
  unfold q k
  rw [hs, hcd]
  ring

lemma dsbs_u (B : Pair) (h : B.dsbs) : B.u = 1 - B.c := by
  unfold u
  rw [B.dsbs_q h, h.1, h.2]
  ring

lemma dsbs_v (B : Pair) (h : B.dsbs) : B.v = B.c := by
  unfold v
  rw [B.dsbs_q h, h.1, h.2]
  ring

/-- The profile at a DSBS, for every symmetric function normalized at one half. -/
theorem dsbs_entropy (B : Pair) (h : B.dsbs) (f : ℝ → ℝ)
    (hsymm : ∀ p ∈ Set.Icc (0 : ℝ) 1, f (1 - p) = f p)
    (hhalf : f (1 / 2) = 0) : B.entropy f = f B.c := by
  unfold entropy expect
  rw [B.dsbs_q h, B.dsbs_u h, B.dsbs_v h, h.1, hhalf, hsymm B.c B.hc]
  ring

end
end Pair
end BinaryPair
