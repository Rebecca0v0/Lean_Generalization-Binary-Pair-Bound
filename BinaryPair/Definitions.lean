import BinaryPair.Functions
import BinaryPair.Model

/-! The KL coefficient and the universal bound of equation (24). Keeping the
definitions separate lets the counterexample proof avoid all paper axioms. -/

namespace BinaryPair

/-- The input-dependent KL contraction coefficient, with deterministic
inputs assigned coefficient zero. -/
noncomputable def Pair.sstar (B : Pair) : ℝ :=
  if B.s = 0 ∨ B.s = 1 then 0 else
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, x ≠ B.s ∧
    r = bernoulliKL (B.c + B.k * x) B.q / bernoulliKL x B.s}

/-- The assertion S(a,b) of equation (24), using the concrete branch inverse. -/
def Admissible (a b : ℝ) : Prop :=
  ∀ B : Pair, B.entropy (phi a) ≤ phi a (phiInv b B.sstar)

/-- Conjecture 1 of the manuscript, proved in `BinaryPair.Conjecture`. -/
def Conjecture1Statement : Prop :=
  ∀ a ∈ Set.Ico (1 / 2 : ℝ) 1, ¬ Admissible a 2

end BinaryPair
