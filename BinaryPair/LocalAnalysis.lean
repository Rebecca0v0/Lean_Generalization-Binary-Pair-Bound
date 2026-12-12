import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import BinaryPair.Model
import BinaryPair.Functions

/-!
# Exact local identities and a corrected Taylor remainder

The weak-channel comparison in Section V-C has a cubic term in general.
This file derives that term from the actual posterior law. It does not assume
that the manuscript's O(k^4) truncation after the quadratic term is valid.

The Taylor coefficients below are arbitrary real numbers. Substituting actual
derivatives is allowed, but the exact identity itself needs no differentiability.
Quantitative remainder conclusions retain their explicit pointwise hypotheses.
-/
namespace BinaryPair
noncomputable section

/-- Exact residual after a cubic Taylor polynomial with supplied coefficients. -/
def cubicResidual (f : ℝ → ℝ) (s a1 a2 a3 p : ℝ) : ℝ :=
  f p - f s - a1 * (p - s) - a2 / 2 * (p - s) ^ 2 -
    a3 / 6 * (p - s) ^ 3

namespace Pair

/-- The third centered moment of the two-atom posterior. -/
def thirdMoment (B : Pair) : ℝ := B.expect (fun p => (p - B.s) ^ 3)

/-- The fourth centered moment, used to control the cubic Taylor remainder. -/
def fourthMoment (B : Pair) : ℝ := B.expect (fun p => (p - B.s) ^ 4)

private lemma weighted_cube (w z : ℝ) : w * z ^ 3 = (w * z) ^ 3 / w ^ 2 := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [hw] <;> ring

private lemma weighted_fourth (w z : ℝ) : w * z ^ 4 = (w * z) ^ 4 / w ^ 3 := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [hw] <;> ring

/-- The missing cubic contribution. The total-division convention also makes
this identity valid at null output masses, where the numerator vanishes. -/
theorem thirdMoment_rational (B : Pair) :
    B.thirdMoment = (B.s * (1 - B.s) * B.k) ^ 3 * (1 - 2 * B.q) /
      (B.q ^ 2 * (1 - B.q) ^ 2) := by
  have hdec : B.thirdMoment = (B.s * (1 - B.s) * B.k) ^ 3 / B.q ^ 2 -
      (B.s * (1 - B.s) * B.k) ^ 3 / (1 - B.q) ^ 2 := by
    unfold thirdMoment expect
    rw [weighted_cube B.q, weighted_cube (1 - B.q),
      B.weighted_center_u, B.weighted_center_v]
    ring
  rw [hdec]
  by_cases hq : B.q = 0
  · have hr : B.s * (1 - B.s) * B.k = 0 := by
      have := B.weighted_center_u
      rw [hq, zero_mul] at this
      exact this.symm
    simp [hr]
  · by_cases hq' : 1 - B.q = 0
    · have hr : B.s * (1 - B.s) * B.k = 0 := by
        have := B.weighted_center_v
        rw [hq', zero_mul] at this
        linarith
      simp [hr]
    · field_simp [hq, hq'] <;> ring

/-- A factored fourth moment; no lower bound on the output masses is hidden. -/
theorem fourthMoment_rational (B : Pair) :
    B.fourthMoment = (B.s * (1 - B.s) * B.k) ^ 4 *
      (1 / B.q ^ 3 + 1 / (1 - B.q) ^ 3) := by
  unfold fourthMoment expect
  rw [weighted_fourth B.q, weighted_fourth (1 - B.q),
    B.weighted_center_u, B.weighted_center_v]
  ring

/-- Exact finite-distribution Taylor decomposition. The linear term vanishes
because the posterior has mean s, not because of any symmetry assumption. -/
theorem entropy_cubic_decomposition (B : Pair) (f : ℝ → ℝ) (a1 a2 a3 : ℝ) :
    B.entropy f = a2 / 2 * B.variance + a3 / 6 * B.thirdMoment +
      B.expect (cubicResidual f B.s a1 a2 a3) := by
  have hm := B.posterior_mean
  unfold expect at hm
  simp only [id_eq] at hm
  unfold entropy variance thirdMoment expect cubicResidual
  linear_combination a1 * hm

/-- Section V-C's actual second and third coefficients in channel coordinates. -/
theorem entropy_cubic_decomposition_rational (B : Pair) (f : ℝ → ℝ)
    (a1 a2 a3 : ℝ) :
    B.entropy f =
      a2 / 2 * (B.s ^ 2 * (1 - B.s) ^ 2 * B.k ^ 2 / (B.q * (1 - B.q))) +
      a3 / 6 * ((B.s * (1 - B.s) * B.k) ^ 3 * (1 - 2 * B.q) /
        (B.q ^ 2 * (1 - B.q) ^ 2)) +
      B.expect (cubicResidual f B.s a1 a2 a3) := by
  rw [B.entropy_cubic_decomposition f a1 a2 a3,
    B.variance_rational, B.thirdMoment_rational]

lemma abs_expect_le (B : Pair) (f : ℝ → ℝ) :
    |B.expect f| ≤ B.expect (fun p => |f p|) := by
  unfold expect
  calc
    |B.q * f B.u + (1 - B.q) * f B.v| ≤
        |B.q * f B.u| + |(1 - B.q) * f B.v| := abs_add _ _
    _ = B.q * |f B.u| + (1 - B.q) * |f B.v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg B.q_mem.1,
        abs_of_nonneg (sub_nonneg.mpr B.q_mem.2)]

/-- A pointwise quartic residual bound yields a quartic-moment error bound.
Only the two posterior locations are needed, so singular endpoints of f do not
force a false global smoothness hypothesis. -/
theorem entropy_cubic_error_bound (B : Pair) (f : ℝ → ℝ) (a1 a2 a3 M : ℝ)
    (hu : |cubicResidual f B.s a1 a2 a3 B.u| ≤ M * (B.u - B.s) ^ 4)
    (hv : |cubicResidual f B.s a1 a2 a3 B.v| ≤ M * (B.v - B.s) ^ 4) :
    |B.entropy f - a2 / 2 * B.variance - a3 / 6 * B.thirdMoment| ≤
      M * B.fourthMoment := by
  have he : B.entropy f - a2 / 2 * B.variance - a3 / 6 * B.thirdMoment =
      B.expect (cubicResidual f B.s a1 a2 a3) := by
    rw [B.entropy_cubic_decomposition f a1 a2 a3]
    ring
  rw [he]
  apply (B.abs_expect_le _).trans
  have h1 := mul_le_mul_of_nonneg_left hu B.q_mem.1
  have h2 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr B.q_mem.2)
  unfold expect fourthMoment
  unfold expect
  nlinarith

/-- The error after keeping only the quadratic term contains the cubic term.
This bound exposes exactly the term omitted in the manuscript. -/
theorem entropy_quadratic_error_bound (B : Pair) (f : ℝ → ℝ) (a1 a2 a3 M : ℝ)
    (hu : |cubicResidual f B.s a1 a2 a3 B.u| ≤ M * (B.u - B.s) ^ 4)
    (hv : |cubicResidual f B.s a1 a2 a3 B.v| ≤ M * (B.v - B.s) ^ 4) :
    |B.entropy f - a2 / 2 * B.variance| ≤
      |a3 / 6 * B.thirdMoment| + M * B.fourthMoment := by
  have h := B.entropy_cubic_error_bound f a1 a2 a3 M hu hv
  calc
    |B.entropy f - a2 / 2 * B.variance| =
        |a3 / 6 * B.thirdMoment +
          (B.entropy f - a2 / 2 * B.variance - a3 / 6 * B.thirdMoment)| := by
      congr 1
      ring
    _ ≤ |a3 / 6 * B.thirdMoment| +
        |B.entropy f - a2 / 2 * B.variance - a3 / 6 * B.thirdMoment| := abs_add _ _
    _ ≤ |a3 / 6 * B.thirdMoment| + M * B.fourthMoment := add_le_add_left h _

/-- A cubic polynomial has a generally nonzero exact cubic contribution. -/
theorem cubic_entropy (B : Pair) :
    B.entropy (fun p => p ^ 3) = 3 * B.s * B.variance + B.thirdMoment := by
  have hm := B.posterior_mean
  unfold expect at hm
  simp only [id_eq] at hm
  unfold entropy variance thirdMoment expect
  linear_combination 3 * B.s ^ 2 * hm

end Pair

/-- The weak-channel path used in the audit: s=1/4 and c₀=1/3. -/
def weakCubicExample (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) : Pair where
  s := 1 / 4
  c := (1 - k) / 3
  d := 2 * (1 - k) / 3
  hs := by norm_num
  hc := by constructor <;> linarith [hk.1, hk.2]
  hd := by constructor <;> linarith [hk.1, hk.2]

lemma weakCubicExample_k (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (weakCubicExample k hk).k = k := by
  unfold Pair.k weakCubicExample
  ring

lemma weakCubicExample_q (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (weakCubicExample k hk).q = 1 / 3 - k / 12 := by
  unfold Pair.q
  rw [weakCubicExample_k]
  change (1 - k) / 3 + k * (1 / 4) = 1 / 3 - k / 12
  ring

/-- Coefficient of k³ for the cubic polynomial along this explicit path. -/
def weakCubicCoefficient (k : ℝ) : ℝ :=
  (3 / 16 : ℝ) ^ 3 * (1 - 2 * (1 / 3 - k / 12)) /
    ((1 / 3 - k / 12) ^ 2 * (1 - (1 / 3 - k / 12)) ^ 2)

/-- An exact identity for actual binary-pair entropies, not a formal power-series
heuristic: discarding the cubic term leaves this explicit nonzero residual. -/
theorem weakCubicExample_residual (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (weakCubicExample k hk).entropy (fun p => p ^ 3) -
      (3 / 4) * (weakCubicExample k hk).variance = weakCubicCoefficient k * k ^ 3 := by
  have h : (weakCubicExample k hk).entropy (fun p => p ^ 3) -
      (3 / 4) * (weakCubicExample k hk).variance =
        (weakCubicExample k hk).thirdMoment := by
    rw [Pair.cubic_entropy]
    change 3 * (1 / 4 : ℝ) * (weakCubicExample k hk).variance +
      (weakCubicExample k hk).thirdMoment -
        (3 / 4) * (weakCubicExample k hk).variance =
          (weakCubicExample k hk).thirdMoment
    ring
  rw [h, Pair.thirdMoment_rational, weakCubicExample_k, weakCubicExample_q]
  change ((1 / 4 : ℝ) * (1 - 1 / 4) * k) ^ 3 *
      (1 - 2 * (1 / 3 - k / 12)) /
      ((1 / 3 - k / 12) ^ 2 * (1 - (1 / 3 - k / 12)) ^ 2) =
        weakCubicCoefficient k * k ^ 3
  unfold weakCubicCoefficient
  ring

@[simp] theorem weakCubicCoefficient_zero : weakCubicCoefficient 0 = 729 / 16384 := by
  norm_num [weakCubicCoefficient]

lemma weakCubicCoefficient_continuousAt_zero : ContinuousAt weakCubicCoefficient 0 := by
  unfold weakCubicCoefficient
  have hn : ContinuousAt (fun k : ℝ => (3 / 16 : ℝ) ^ 3 *
      (1 - 2 * (1 / 3 - k / 12))) 0 := by fun_prop
  have hd : ContinuousAt (fun k : ℝ =>
      (1 / 3 - k / 12) ^ 2 * (1 - (1 / 3 - k / 12)) ^ 2) 0 := by fun_prop
  exact hn.div hd (by norm_num)

/-- A nonzero limiting coefficient certifies that the cubic contribution is
not an artefact of a numerical fit. -/
theorem weakCubicCoefficient_tendsto :
    Filter.Tendsto weakCubicCoefficient (nhds 0) (nhds (729 / 16384)) := by
  simpa only [weakCubicCoefficient_zero] using weakCubicCoefficient_continuousAt_zero.tendsto

/-- This exact positive remainder occurs for every nonzero point on the path. -/
theorem weakCubicExample_residual_pos (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hkpos : 0 < k) :
    0 < (weakCubicExample k hk).entropy (fun p => p ^ 3) -
      (3 / 4) * (weakCubicExample k hk).variance := by
  rw [weakCubicExample_residual]
  have hq : 0 < (1 / 3 : ℝ) - k / 12 := by linarith [hk.2]
  have hq' : 0 < 1 - ((1 / 3 : ℝ) - k / 12) := by linarith [hk.1]
  have hc : 0 < 1 - 2 * ((1 / 3 : ℝ) - k / 12) := by linarith [hk.1]
  unfold weakCubicCoefficient
  positivity

/-- The scalar extension of the exact cubic-polynomial entropy remainder.
It agrees with `weakCubicExample_residual` on all admissible path parameters. -/
def weakCubicRemainder (k : ℝ) : ℝ := weakCubicCoefficient k * k ^ 3

open Filter
open scoped Topology

/-- The normalized cubic residual has a nonzero limit on the punctured
neighborhood; the value at k=0 is irrelevant to an asymptotic expansion. -/
theorem weakCubicRemainder_div_cube_tendsto :
    Tendsto (fun k : ℝ => weakCubicRemainder k / k ^ 3)
      (𝓝[≠] 0) (𝓝 (729 / 16384)) := by
  have heq : weakCubicCoefficient =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun k => weakCubicRemainder k / k ^ 3) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk0 : k ≠ 0 := by simpa using hk
    unfold weakCubicRemainder
    field_simp [hk0]
  exact Tendsto.congr' heq
    (weakCubicCoefficient_tendsto.mono_left nhdsWithin_le_nhds)

/-- The explicit residual is O(k³). This conclusion is an asymptotic theorem,
not just a statement about a finite set of sampled channels. -/
theorem weakCubicRemainder_isBigO_cube :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) weakCubicRemainder (fun k => k ^ 3) := by
  have hc := weakCubicCoefficient_tendsto.isBigO_one ℝ
  have h := hc.mul (Asymptotics.isBigO_refl (fun k : ℝ => k ^ 3) (𝓝 0))
  simpa only [one_mul, weakCubicRemainder] using h

/-- A concrete failure of quartic truncation for an actual posterior entropy.
Together with the exact channel identity, this proves that the cubic term
cannot be discarded solely because the channels approach independence. -/
theorem weakCubicRemainder_not_isBigO_fourth :
    ¬ Asymptotics.IsBigO (𝓝 (0 : ℝ)) weakCubicRemainder (fun k => k ^ 4) := by
  intro h
  have hp : Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun k : ℝ => k ^ 4)
      (fun k => k ^ 3) := Asymptotics.isLittleO_pow_pow (by norm_num : 3 < 4)
  have hz := (h.trans_isLittleO hp).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have he : (0 : ℝ) = 729 / 16384 :=
    tendsto_nhds_unique hz weakCubicRemainder_div_cube_tendsto
  norm_num at he

/-- The same obstruction holds as k approaches zero through positive, valid
channel parameters. Thus it is not caused by the scalar extension to k<0. -/
theorem weakCubicRemainder_not_isBigO_fourth_right :
    ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) weakCubicRemainder (fun k => k ^ 4) := by
  intro h
  have hp : Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun k : ℝ => k ^ 4)
      (fun k => k ^ 3) := Asymptotics.isLittleO_pow_pow (by norm_num : 3 < 4)
  have hz := (h.trans_isLittleO (hp.mono nhdsWithin_le_nhds)).tendsto_div_nhds_zero
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (by
    intro k hk
    simpa using (ne_of_gt hk : k ≠ 0))
  have he : (0 : ℝ) = 729 / 16384 := tendsto_nhds_unique hz
    (weakCubicRemainder_div_cube_tendsto.mono_left hle)
  norm_num at he

/-- The explicit first derivative of the Shannon member. -/
def shannonFirst (s : ℝ) : ℝ := (Real.log s - Real.log (1 - s)) / Real.log 2

/-- The explicit second derivative of the Shannon member. -/
def shannonSecond (s : ℝ) : ℝ := 1 / (s * (1 - s) * Real.log 2)

/-- The explicit third derivative of the Shannon member. -/
def shannonThird (s : ℝ) : ℝ := (2 * s - 1) / (s ^ 2 * (1 - s) ^ 2 * Real.log 2)

private lemma log_two_ne_zero : Real.log (2 : ℝ) ≠ 0 :=
  ne_of_gt (Real.log_pos (by norm_num))

/-- These calculus facts follow from the concrete entropy formula; they are
not additions to the trusted Chen--Nair/Guo interface. -/
theorem hasDerivAt_phi_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (phi 1) (shannonFirst s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs.1
  have hs1 : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
  have hx := hasDerivAt_id' s
  have hy := (hasDerivAt_const s (1 : ℝ)).sub hx
  have hterm := (hx.mul (Real.hasDerivAt_log hs0)).add (hy.mul (hy.log hs1))
  have h := (hasDerivAt_const s (1 : ℝ)).add (hterm.div_const (Real.log 2))
  have hfun : (fun p : ℝ =>
      1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2) = phi 1 := by
    ext p
    simp only [phi_one, binaryEntropy]
    ring
  change HasDerivAt (fun p : ℝ =>
    1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2) _ s at h
  rw [hfun] at h
  convert h using 1 <;> simp only [shannonFirst] <;>
    field_simp [hs0, hs1, log_two_ne_zero] <;> ring

theorem hasDerivAt_shannonFirst {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt shannonFirst (shannonSecond s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs.1
  have hs1 : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
  have hy := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
  have h := ((Real.hasDerivAt_log hs0).sub (hy.log hs1)).div_const (Real.log 2)
  change HasDerivAt shannonFirst _ s at h
  convert h using 1 <;> simp only [shannonSecond] <;>
    field_simp [hs0, hs1, log_two_ne_zero] <;> ring

theorem hasDerivAt_shannonSecond {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt shannonSecond (shannonThird s) s := by
  have hs0 : s ≠ 0 := ne_of_gt hs.1
  have hs1 : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
  have hy := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)
  have hden := ((hasDerivAt_id' s).mul hy).mul_const (Real.log 2)
  have hd : s * (1 - s) * Real.log 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs0 hs1) log_two_ne_zero
  have h := (hasDerivAt_const s (1 : ℝ)).div hden hd
  change HasDerivAt shannonSecond _ s at h
  convert h using 1 <;> simp only [shannonThird] <;>
    field_simp [hs0, hs1, log_two_ne_zero] <;> ring

theorem deriv_phi_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (phi 1) s = shannonFirst s := (hasDerivAt_phi_one hs).deriv

theorem hasDerivAt_deriv_phi_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (phi 1)) (shannonSecond s) s := by
  apply (hasDerivAt_shannonFirst hs).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with p hp
  exact deriv_phi_one hp

theorem deriv2_phi_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (phi 1)) s = shannonSecond s :=
  (hasDerivAt_deriv_phi_one hs).deriv

theorem hasDerivAt_deriv2_phi_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (deriv (phi 1))) (shannonThird s) s := by
  apply (hasDerivAt_shannonSecond hs).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with p hp
  exact deriv2_phi_one hp

theorem deriv3_phi_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (deriv (phi 1))) s = shannonThird s :=
  (hasDerivAt_deriv2_phi_one hs).deriv

/-- Equation (18)'s Shannon exception: every interior input has ratio one,
so the maximizer cannot be unique at index one. -/
theorem shannon_curvature_ratio {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    4 * s * (1 - s) * deriv (deriv (phi 1)) s /
      deriv (deriv (phi 1)) (1 / 2) = 1 := by
  rw [deriv2_phi_one hs, deriv2_phi_one (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
  unfold shannonSecond
  field_simp [ne_of_gt hs.1, ne_of_gt (sub_pos.mpr hs.2), log_two_ne_zero] <;> ring

/-- The actual Shannon cubic coefficient in the audited weak-channel path is
nonzero. This checks the derivative and moment factors independently of any
numerical differentiation or claimed Taylor remainder. -/
theorem shannon_cubic_coefficient :
    deriv (deriv (deriv (phi 1))) (1 / 4) / 6 * weakCubicCoefficient 0 =
      -27 / (256 * Real.log 2) := by
  rw [deriv3_phi_one (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1),
    weakCubicCoefficient_zero]
  unfold shannonThird
  field_simp [log_two_ne_zero] <;> ring

theorem shannon_cubic_coefficient_ne_zero :
    deriv (deriv (deriv (phi 1))) (1 / 4) / 6 * weakCubicCoefficient 0 ≠ 0 := by
  rw [shannon_cubic_coefficient]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) log_two_ne_zero)

/-- The Shannon function is smooth on the interior, up to analytic order. -/
theorem contDiffOn_phi_one_order (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (phi 1) (Set.Ioo (0 : ℝ) 1) := by
  have hphi : phi 1 = (fun p : ℝ =>
      1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2) := by
    ext p
    simp only [phi_one, binaryEntropy]
    ring
  rw [hphi]
  have hx : ContDiffOn ℝ n (fun p : ℝ => p) (Set.Ioo (0 : ℝ) 1) := contDiffOn_id
  have hy := (contDiffOn_const :
    ContDiffOn ℝ n (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1)).sub hx
  have hlx := hx.log (fun p hp => ne_of_gt hp.1)
  have hly := hy.log (fun p hp => ne_of_gt (sub_pos.mpr hp.2))
  exact contDiffOn_const.add (((hx.mul hlx).add (hy.mul hly)).div_const (Real.log 2))

theorem contDiffOn_phi_one (n : ℕ) :
    ContDiffOn ℝ n (phi 1) (Set.Ioo (0 : ℝ) 1) :=
  contDiffOn_phi_one_order n

/-- On an open set the derivatives in the Taylor polynomial are ordinary derivatives. -/
lemma iteratedDerivWithin_open_eq (f : ℝ → ℝ) (n : ℕ)
    {S : Set ℝ} (hS : IsOpen S) {s : ℝ} (hs : s ∈ S) :
    iteratedDerivWithin n f S s = iteratedDeriv n f s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (hS.mem_nhds hs),
      iteratedDeriv_succ]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hS.mem_nhds hs] with p hp
    exact ih hp

/-- A genuine Peano remainder theorem for the actual Shannon member. The
quadratic-only expression has a cubic term, whereas subtraction through cubic
order leaves o((p-s)^3). -/
theorem shannon_cubicResidual_isLittleO {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Asymptotics.IsLittleO (𝓝 s)
      (cubicResidual (phi 1) s (shannonFirst s) (shannonSecond s) (shannonThird s))
      (fun p => (p - s) ^ 3) := by
  have ht := taylor_isLittleO (convex_Ioo (0 : ℝ) 1) hs (contDiffOn_phi_one 3)
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hs.1 hs.2)] at ht
  have hD (n : ℕ) : iteratedDerivWithin n (phi 1) (Set.Ioo (0 : ℝ) 1) s =
      iteratedDeriv n (phi 1) s := iteratedDerivWithin_open_eq _ n isOpen_Ioo hs
  have he : (fun p => phi 1 p - taylorWithinEval (phi 1) 3 (Set.Ioo (0 : ℝ) 1) s p) =
      cubicResidual (phi 1) s (shannonFirst s) (shannonSecond s) (shannonThird s) := by
    ext p
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, hD,
      iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul]
    rw [deriv_phi_one hs, deriv2_phi_one hs, deriv3_phi_one hs]
    norm_num [cubicResidual, Nat.factorial] <;> ring
  rw [he] at ht
  exact ht

end
end BinaryPair
