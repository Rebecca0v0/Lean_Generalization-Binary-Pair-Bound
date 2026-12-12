import BinaryPair.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Concrete real functions from equations (3), (5), (9), and (24).
Real division and logarithm are total. KL is used with an interior reference
input; deterministic inputs are treated separately in `sstar`.
-/
namespace BinaryPair

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

noncomputable def phi (a p : ℝ) : ℝ :=
  if a = 1 then 1 - binaryEntropy p
  else 1 - a / (1 - a) *
    (Real.rpow (Real.rpow p a + Real.rpow (1 - p) a)
      ((Real.log a / Real.log 2) / (a - 1)) - 1)

/-- The decreasing-branch inverse; its inverse laws are proved in Inverse.lean. -/
noncomputable def phiInv (a t : ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 (1 / 2) ∧ phi a p = t}

noncomputable def profile (a t : ℝ) : ℝ := phi a ((1 - Real.sqrt t) / 2)

noncomputable def transport (a b : ℝ) (t : ℝ) : ℝ := phi b (phiInv a t)

noncomputable def bernoulliKL (x s : ℝ) : ℝ :=
  x * Real.log (x / s) + (1 - x) * Real.log ((1 - x) / (1 - s))

@[simp] theorem phi_one (p : ℝ) : phi 1 p = 1 - binaryEntropy p := by
  simp [phi]

lemma profile_input_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1 - Real.sqrt t) / 2 ∈ Set.Icc 0 (1 / 2) := by
  have hn := Real.sqrt_nonneg t
  have hu : Real.sqrt t ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht.2
  constructor <;> linarith

end BinaryPair
