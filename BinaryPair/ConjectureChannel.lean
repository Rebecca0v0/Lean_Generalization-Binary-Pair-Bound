import BinaryPair.ConjectureKL
import BinaryPair.Definitions

/-!
# A weak channel with fixed output mass 3/4

The input is balanced. For any alternative input (1+z)/2, the corresponding
output mass is 3(1+tz)/4. The KL estimates can therefore be applied uniformly
in z. Completing a square keeps the sharp fourth-order correction in the
upper bound on the supremum, even when z tends to zero with t.
-/

namespace BinaryPair
namespace AsymmetricChannel
noncomputable section

def pair (t : ℝ) (ht : t ∈ Set.Ioo 0 (1 / 12)) : Pair where
  s := 1 / 2
  c := 3 * (1 - t) / 4
  d := (1 - 3 * t) / 4
  hs := by norm_num
  hc := by constructor <;> linarith [ht.1, ht.2]
  hd := by constructor <;> linarith [ht.1, ht.2]

variable {t : ℝ}

lemma output (ht : t ∈ Set.Ioo 0 (1 / 12)) : (pair t ht).q = 3 / 4 := by
  unfold Pair.q Pair.k
  dsimp only [pair]
  ring

lemma entropy (ht : t ∈ Set.Ioo 0 (1 / 12)) (f : ℝ → ℝ) :
    (pair t ht).entropy f =
      (3 * f ((1 - -t) / 2) + f ((1 - 3 * t) / 2)) / 4 - f (1 / 2) := by
  have hu : (pair t ht).u = (1 - -t) / 2 := by
    rw [Pair.u, output]
    dsimp only [pair]
    ring
  have hv : (pair t ht).v = (1 - 3 * t) / 2 := by
    rw [Pair.v, output]
    dsimp only [pair]
    ring
  rw [Pair.entropy, Pair.expect, output, hu, hv]
  dsimp only [pair]
  ring

/-- A uniform upper envelope for the KL quotient, of the form 3t²+2t⁴+O(t⁶). -/
def bound (t : ℝ) : ℝ := t ^ 2 * (3 + 2 * t ^ 2 / (1 - 48 * t ^ 2))

private lemma small_sq (ht : t ∈ Set.Ioo 0 (1 / 12)) : t ^ 2 < 1 / 144 := by
  nlinarith [ht.1, ht.2]

lemma bound_le (ht : t ∈ Set.Ioo 0 (1 / 12)) : bound t ≤ (2 * t) ^ 2 := by
  have hd : 0 < 1 - 48 * t ^ 2 := by linarith [small_sq ht]
  have hf : 2 * t ^ 2 / (1 - 48 * t ^ 2) ≤ 1 :=
    (div_le_one hd).mpr (by linarith [small_sq ht])
  unfold bound
  nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg t)]

private lemma polynomial_bound (ht : t ∈ Set.Ioo 0 (1 / 12)) (z : ℝ) :
    3 * (t * z) ^ 2 / 2 + (t * z) ^ 3 + 12 * (t * z) ^ 4 ≤
      bound t * (z ^ 2 / 2 + z ^ 4 / 12) := by
  have hd : 0 < 1 - 48 * t ^ 2 := by linarith [small_sq ht]
  rw [← sub_nonneg]
  have hid :
      bound t * (z ^ 2 / 2 + z ^ 4 / 12) -
        (3 * (t * z) ^ 2 / 2 + (t * z) ^ 3 + 12 * (t * z) ^ 4) =
      (t ^ 2 * z ^ 2 * ((1 - 48 * t ^ 2) * z - 2 * t) ^ 2 / 4 +
        t ^ 4 * z ^ 4 / 6) / (1 - 48 * t ^ 2) := by
    unfold bound
    field_simp [hd.ne']
    ring
  rw [hid]
  positivity

private lemma ratio_le (ht : t ∈ Set.Ioo 0 (1 / 12)) {z : ℝ}
    (hz : z ∈ Set.Icc (-1) 1) (hne : z ≠ 0) :
    bernoulliKL (3 * (1 + t * z) / 4) (3 / 4) /
      bernoulliKL ((1 + z) / 2) (1 / 2) ≤ bound t := by
  have hw : t * z ∈ Set.Icc (-(1 / 6)) (1 / 6) := by
    constructor
    · linarith [mul_le_mul_of_nonneg_left hz.1 ht.1.le, ht.2]
    · linarith [mul_le_mul_of_nonneg_left hz.2 ht.1.le, ht.2]
  have hd : 0 < 1 - 48 * t ^ 2 := by linarith [small_sq ht]
  have hb : 0 ≤ bound t := by unfold bound; positivity
  have hi := kl_input_lower hz
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) hi)).mpr
  exact (kl_output_upper hw).trans
    ((polynomial_bound ht z).trans (mul_le_mul_of_nonneg_left hi hb))

/-- Bounds on the actual supremum over all competing input laws. No
optimizer or local approximation to the supremum is assumed. -/
theorem sstar_bounds (ht : t ∈ Set.Ioo 0 (1 / 12)) :
    (pair t ht).sstar ∈ Set.Icc 0 (bound t) := by
  have hs : (pair t ht).s = 1 / 2 := rfl
  rw [Pair.sstar, hs, if_neg (by norm_num : ¬ ((1 : ℝ) / 2 = 0 ∨ 1 / 2 = 1)), output]
  constructor
  · apply Real.sSup_nonneg'
    refine ⟨_, ⟨0, by norm_num, by norm_num, rfl⟩, ?_⟩
    rw [mul_zero, add_zero]
    exact div_nonneg (bernoulliKL_nonneg (pair t ht).hc (by norm_num))
      (bernoulliKL_nonneg (by norm_num) (by norm_num))
  · apply csSup_le
    · exact ⟨_, 0, by norm_num, by norm_num, rfl⟩
    rintro r ⟨x, hx, hne, rfl⟩
    have hz : 2 * x - 1 ∈ Set.Icc (-1) 1 := by
      constructor <;> linarith [hx.1, hx.2]
    have h := ratio_le ht hz (by intro he; apply hne; linarith)
    rw [show (1 + (2 * x - 1)) / 2 = x by ring] at h
    have he : (pair t ht).c + (pair t ht).k * x =
        3 * (1 + t * (2 * x - 1)) / 4 := by
      unfold Pair.k
      dsimp only [pair]
      ring
    rwa [he]

end
end AsymmetricChannel
end BinaryPair
