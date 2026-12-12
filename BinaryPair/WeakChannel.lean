import BinaryPair.CurvatureTaylor

/-!
# The actual second-order weak-channel asymptotic

For arbitrary interior s and c₀, set c=c₀(1-k) and d=(1-c₀)(1-k).
The output mass is q(k)=c₀+(s-c₀)k. The literal Φ entropy has its exact-q
quadratic term plus o(k²), and its quotient by k² has the predicted limit.
No quartic remainder or cancellation of the cubic term is asserted.
-/
namespace BinaryPair
noncomputable section
open Filter
open scoped Topology

/-- The two fixed interior parameters of a channel approaching independence. -/
structure WeakChannel where
  s : ℝ
  c₀ : ℝ
  hs : s ∈ Set.Ioo (0 : ℝ) 1
  hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1

namespace WeakChannel

def pair (W : WeakChannel) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) : Pair where
  s := W.s
  c := W.c₀ * (1 - k)
  d := (1 - W.c₀) * (1 - k)
  hs := ⟨W.hs.1.le, W.hs.2.le⟩
  hc := ⟨mul_nonneg W.hc₀.1.le (sub_nonneg.mpr hk.2),
    (mul_le_mul_of_nonneg_left (by linarith [hk.1] : 1 - k ≤ 1) W.hc₀.1.le).trans
      (by simpa using W.hc₀.2.le)⟩
  hd := ⟨mul_nonneg (sub_nonneg.mpr W.hc₀.2.le) (sub_nonneg.mpr hk.2),
    (mul_le_mul_of_nonneg_left (by linarith [hk.1] : 1 - k ≤ 1)
      (sub_nonneg.mpr W.hc₀.2.le)).trans (by linarith [W.hc₀.1])⟩

def output (W : WeakChannel) (k : ℝ) : ℝ := W.c₀ + (W.s - W.c₀) * k
def factorU (W : WeakChannel) (k : ℝ) : ℝ := W.s * (1 - W.s) / W.output k
def factorV (W : WeakChannel) (k : ℝ) : ℝ := -(W.s * (1 - W.s)) / (1 - W.output k)
def posteriorU (W : WeakChannel) (k : ℝ) : ℝ := W.s + k * W.factorU k
def posteriorV (W : WeakChannel) (k : ℝ) : ℝ := W.s + k * W.factorV k

lemma pair_k (W : WeakChannel) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (W.pair k hk).k = k := by
  unfold Pair.k pair
  ring

lemma pair_q (W : WeakChannel) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (W.pair k hk).q = W.output k := by
  unfold Pair.q
  rw [pair_k]
  change W.c₀ * (1 - k) + k * W.s = W.c₀ + (W.s - W.c₀) * k
  ring

lemma output_mem (W : WeakChannel) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    W.output k ∈ Set.Ioo (0 : ℝ) 1 := by
  have he : W.output k = (1 - k) * W.c₀ + k * W.s := by unfold output; ring
  rw [he]
  simpa only [smul_eq_mul] using
    (convex_Ioo (0 : ℝ) 1) W.hc₀ W.hs (sub_nonneg.mpr hk.2) hk.1
      (by ring : (1 - k) + k = 1)

lemma pair_u (W : WeakChannel) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (W.pair k hk).u = W.posteriorU k := by
  have hq : W.output k ≠ 0 := ne_of_gt (W.output_mem hk).1
  unfold Pair.u
  rw [pair_q]
  change W.s * (1 - (1 - W.c₀) * (1 - k)) / W.output k =
    W.s + k * (W.s * (1 - W.s) / W.output k)
  field_simp [hq]
  unfold output
  ring

lemma pair_v (W : WeakChannel) (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (W.pair k hk).v = W.posteriorV k := by
  have hq : 1 - W.output k ≠ 0 := ne_of_gt (sub_pos.mpr (W.output_mem hk).2)
  unfold Pair.v
  rw [pair_q]
  change W.s * ((1 - W.c₀) * (1 - k)) / (1 - W.output k) =
    W.s + k * (-(W.s * (1 - W.s)) / (1 - W.output k))
  field_simp [hq]
  unfold output
  ring

lemma output_continuous (W : WeakChannel) : Continuous W.output := by
  unfold output
  fun_prop

lemma output_tendsto (W : WeakChannel) : Tendsto W.output (𝓝 0) (𝓝 W.c₀) := by
  simpa only [output, mul_zero, add_zero] using W.output_continuous.tendsto 0

lemma factorU_tendsto (W : WeakChannel) :
    Tendsto W.factorU (𝓝 0) (𝓝 (W.s * (1 - W.s) / W.c₀)) := by
  exact tendsto_const_nhds.div W.output_tendsto (ne_of_gt W.hc₀.1)

lemma factorV_tendsto (W : WeakChannel) :
    Tendsto W.factorV (𝓝 0) (𝓝 (-(W.s * (1 - W.s)) / (1 - W.c₀))) := by
  exact tendsto_const_nhds.div (tendsto_const_nhds.sub W.output_tendsto)
    (ne_of_gt (sub_pos.mpr W.hc₀.2))

/-- Actual Taylor residual, rather than a hypothesis on an unspecified function. -/
def residual (W : WeakChannel) (a p : ℝ) : ℝ :=
  phi a p - phi a W.s - deriv (phi a) W.s * (p - W.s) -
    deriv (deriv (phi a)) W.s / 2 * (p - W.s) ^ 2

def error (W : WeakChannel) (a k : ℝ) : ℝ :=
  W.output k * W.residual a (W.posteriorU k) +
    (1 - W.output k) * W.residual a (W.posteriorV k)

/-- Coefficient of k² with the exact output mass retained. -/
def coefficient (W : WeakChannel) (a k : ℝ) : ℝ :=
  deriv (deriv (phi a)) W.s / 2 *
    (W.s ^ 2 * (1 - W.s) ^ 2 / (W.output k * (1 - W.output k)))

private lemma littleO_square_along_linear_displacement {r g : ℝ → ℝ} {s l : ℝ}
    (hr : Asymptotics.IsLittleO (𝓝 s) r (fun p => (p - s) ^ 2))
    (hg : Tendsto g (𝓝 0) (𝓝 l)) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun k => r (s + k * g k))
      (fun k => k ^ 2) := by
  have hin : Tendsto (fun k : ℝ => s + k * g k) (𝓝 0) (𝓝 s) := by
    have h0 : Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0) := tendsto_id
    have hs : Tendsto (fun _ : ℝ => s) (𝓝 0) (𝓝 s) := tendsto_const_nhds
    simpa only [zero_mul, add_zero] using hs.add (h0.mul hg)
  have hdisp : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun k => k * g k) (fun k => k) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun k : ℝ => k) (𝓝 0)).mul (hg.isBigO_one ℝ)
  have hcomp : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun k => r (s + k * g k)) (fun k => (k * g k) ^ 2) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using hr.comp_tendsto hin
  exact hcomp.trans_isBigO (hdisp.pow 2)

lemma error_isLittleO (W : WeakChannel) (a : ℝ) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (W.error a) (fun k => k ^ 2) := by
  have hr : Asymptotics.IsLittleO (𝓝 W.s) (W.residual a)
      (fun p => (p - W.s) ^ 2) := phi_quadraticResidual_isLittleO a W.hs
  have hu : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun k => W.residual a (W.posteriorU k)) (fun k => k ^ 2) :=
    littleO_square_along_linear_displacement hr W.factorU_tendsto
  have hv : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun k => W.residual a (W.posteriorV k)) (fun k => k ^ 2) :=
    littleO_square_along_linear_displacement hr W.factorV_tendsto
  have hq := W.output_tendsto.isBigO_one ℝ
  have hqc : Tendsto (fun k => 1 - W.output k) (𝓝 0) (𝓝 (1 - W.c₀)) :=
    tendsto_const_nhds.sub W.output_tendsto
  simpa only [one_mul, error] using
    (hq.mul_isLittleO hu).add ((hqc.isBigO_one ℝ).mul_isLittleO hv)

/-- An exact identity for every valid member of the path. -/
theorem pair_entropy (W : WeakChannel) (a k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    (W.pair k hk).entropy (phi a) = W.coefficient a k * k ^ 2 + W.error a k := by
  have h := (W.pair k hk).entropy_cubic_decomposition (phi a)
    (deriv (phi a) W.s) (deriv (deriv (phi a)) W.s) 0
  have hr : cubicResidual (phi a) (W.pair k hk).s (deriv (phi a) W.s)
      (deriv (deriv (phi a)) W.s) 0 = W.residual a := by
    ext p
    simp only [cubicResidual, pair, residual, zero_div, zero_mul, sub_zero]
  rw [hr, Pair.variance_rational, pair_k, pair_q] at h
  simp only [zero_div, zero_mul, add_zero] at h
  unfold Pair.expect at h
  rw [pair_q, pair_u, pair_v] at h
  change (W.pair k hk).entropy (phi a) =
    deriv (deriv (phi a)) W.s / 2 *
      (W.s ^ 2 * (1 - W.s) ^ 2 * k ^ 2 / (W.output k * (1 - W.output k))) +
    (W.output k * W.residual a (W.posteriorU k) +
      (1 - W.output k) * W.residual a (W.posteriorV k)) at h
  rw [h]
  unfold coefficient error
  ring

/-- A total extension of the literal binary-pair entropy. Only k∈[0,1]
is used by the right-sided asymptotic. -/
def entropy (W : WeakChannel) (a k : ℝ) : ℝ :=
  if hk : k ∈ Set.Icc (0 : ℝ) 1 then (W.pair k hk).entropy (phi a) else 0

lemma entropy_of_mem (W : WeakChannel) (a k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    W.entropy a k = (W.pair k hk).entropy (phi a) := by
  simp only [entropy, dif_pos hk]

lemma entropy_eventuallyEq (W : WeakChannel) (a : ℝ) :
    W.entropy a =ᶠ[𝓝[>] (0 : ℝ)] (fun k => W.coefficient a k * k ^ 2 + W.error a k) := by
  have h1 : ∀ᶠ k : ℝ in 𝓝[>] 0, k < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h1] with k hk0 hk1
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hk0, le_of_lt hk1⟩
  rw [W.entropy_of_mem a k hk]
  exact W.pair_entropy a k hk

/-- The corrected general local expansion: the exact-q quadratic term has
an o(k²) remainder for the actual Φ family. -/
theorem entropy_quadratic_isLittleO (W : WeakChannel) (a : ℝ) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun k => W.entropy a k - W.coefficient a k * k ^ 2) (fun k => k ^ 2) := by
  apply ((W.error_isLittleO a).mono nhdsWithin_le_nhds).congr' ?_
    Filter.EventuallyEq.rfl
  filter_upwards [W.entropy_eventuallyEq a] with k hk
  rw [hk]
  ring

lemma coefficient_tendsto (W : WeakChannel) (a : ℝ) :
    Tendsto (W.coefficient a) (𝓝 (0 : ℝ))
      (𝓝 (deriv (deriv (phi a)) W.s * W.s ^ 2 * (1 - W.s) ^ 2 /
        (2 * W.c₀ * (1 - W.c₀)))) := by
  have hd : Tendsto (fun k => W.output k * (1 - W.output k)) (𝓝 0)
      (𝓝 (W.c₀ * (1 - W.c₀))) :=
    W.output_tendsto.mul (tendsto_const_nhds.sub W.output_tendsto)
  have hn : Tendsto (fun _ : ℝ => W.s ^ 2 * (1 - W.s) ^ 2) (𝓝 0)
      (𝓝 (W.s ^ 2 * (1 - W.s) ^ 2)) := tendsto_const_nhds
  have h := (tendsto_const_nhds : Tendsto
      (fun _ : ℝ => deriv (deriv (phi a)) W.s / 2) (𝓝 0)
      (𝓝 (deriv (deriv (phi a)) W.s / 2))).mul
    (hn.div hd
      (mul_ne_zero (ne_of_gt W.hc₀.1) (ne_of_gt (sub_pos.mpr W.hc₀.2))))
  have he : deriv (deriv (phi a)) W.s / 2 *
      (W.s ^ 2 * (1 - W.s) ^ 2 / (W.c₀ * (1 - W.c₀))) =
      deriv (deriv (phi a)) W.s * W.s ^ 2 * (1 - W.s) ^ 2 /
        (2 * W.c₀ * (1 - W.c₀)) := by
    field_simp [ne_of_gt W.hc₀.1, ne_of_gt (sub_pos.mpr W.hc₀.2)] <;> ring
  rw [he] at h
  exact h

/-- The second-order limit for the literal entropy of arbitrary interior
weak channels. In particular this holds at every positive Rényi index. -/
theorem entropy_div_square_tendsto (W : WeakChannel) (a : ℝ) :
    Tendsto (fun k => W.entropy a k / k ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (deriv (phi a)) W.s * W.s ^ 2 * (1 - W.s) ^ 2 /
        (2 * W.c₀ * (1 - W.c₀)))) := by
  have he := (W.entropy_quadratic_isLittleO a).tendsto_div_nhds_zero
  have hs : Tendsto (fun k =>
      W.coefficient a k + (W.entropy a k - W.coefficient a k * k ^ 2) / k ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (deriv (phi a)) W.s * W.s ^ 2 * (1 - W.s) ^ 2 /
        (2 * W.c₀ * (1 - W.c₀)) + 0)) :=
    ((W.coefficient_tendsto a).mono_left nhdsWithin_le_nhds).add he
  apply Tendsto.congr' ?_ (by simpa only [add_zero] using hs)
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := ne_of_gt hk
  field_simp [hk0] <;> ring

end WeakChannel
end
end BinaryPair
