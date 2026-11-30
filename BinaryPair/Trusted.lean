import BinaryPair.Functions
import BinaryPair.Model
import BinaryPair.Transfer

/-!
# Explicit trust boundary

Only results of the two references authorized by the user occur as axioms here.
No theorem of the new manuscript, numerical claim, or conjecture is an axiom.
The analytic axioms package [5, Lemma 1] and the two separate composition
results [5, Lemmas 2 and 4], in the equivalent Phi coordinates. Inverse laws and
strict monotonicity record the decreasing-branch convention used in that paper.
The cross case across index 1 is proved in `Family.lean`, not assumed here.

[4] Q. Guo, arXiv:2611.02392v1 (2026).
[5] Z. Chen and C. Nair, ISIT 2024, extended author version,
    https://chandra.ie.cuhk.edu.hk/pub/papers/HC/BF-conj.pdf.
-/
namespace BinaryPair

noncomputable def Pair.sstar (B : Pair) : ℝ :=
  if B.s = 0 ∨ B.s = 1 then 0 else
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, x ≠ B.s ∧
    r = bernoulliKL (B.c + B.k * x) B.q / bernoulliKL x B.s}

namespace ChenNair

/-- [5, Lemma 1], normalization, range, symmetry and branch order. -/
axiom phi_mem {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc 0 1) :
  phi a p ∈ Set.Icc 0 1
axiom phi_zero {a : ℝ} (ha : 0 < a) : phi a 0 = 1
axiom phi_half {a : ℝ} (ha : 0 < a) : phi a (1 / 2) = 0
axiom phi_symm {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc 0 1) :
  phi a (1 - p) = phi a p
axiom phi_strictAnti {a : ℝ} (ha : 0 < a) :
  StrictAntiOn (phi a) (Set.Icc 0 (1 / 2))
axiom phi_two {p : ℝ} (hp : p ∈ Set.Icc 0 1) : phi 2 p = (2 * p - 1) ^ 2
axiom phi_hellinger {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
  phi (1 / 2) p = 1 - 2 * Real.sqrt (p * (1 - p))

/-- Inverse convention of [5, §III], for the branch of Lemma 1. -/
axiom inv_mem {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc 0 1) :
  phiInv a t ∈ Set.Icc 0 (1 / 2)
axiom right_inverse {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Icc 0 1) :
  phi a (phiInv a t) = t
axiom left_inverse {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Icc 0 (1 / 2)) :
  phiInv a (phi a p) = p

/-- [5, Lemma 2], in complementary Phi coordinates, with the normalization
and strict monotonicity supplied by [5, Lemma 1 and §III]. -/
axiom lower_transfer {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
  TransferMap (transport a b)

/-- [5, Lemma 4], with the same change of coordinates and normalization. -/
axiom upper_transfer {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
  TransferMap (transport a b)

/-- [5, Remark 6]: the removable limit at index one is Shannon entropy.
Only continuity at this one index is imported; all other index continuity is
proved from the explicit formula in `Continuity.lean`. -/
axiom phi_continuousAt_one {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
  ContinuousAt (fun a : ℝ => phi a p) 1

end ChenNair

namespace Guo

/-- [4, §2], range of the KL contraction coefficient. -/
axiom sstar_mem (B : Pair) : B.sstar ∈ Set.Icc 0 1

/-- [4, Theorem 2.1], in bits and posterior-entropy notation. -/
axiom sharp (B : Pair) : B.entropy (phi 1) ≤ profile 1 B.sstar
axiom sharp_eq_iff (B : Pair) :
  B.entropy (phi 1) = profile 1 B.sstar ↔ B.independent ∨ B.dsbs

/-- Elementary specializations explicitly used in [4, §§2,3,8]. -/
axiom independent_sstar (B : Pair) (h : B.independent) : B.sstar = 0
axiom dsbs_sstar (B : Pair) (h : B.dsbs) : B.sstar = (1 - 2 * B.c) ^ 2

/-- [4, Lemma D.1]; both input and nontrivial Z-channel hypotheses retained. -/
axiom z_channel (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    (hc : B.c ∈ Set.Ioo 0 1) (hd : B.d = 0) :
  B.sstar = Real.log B.q / Real.log B.s

/-- [4, §4.2, equations (4.3)--(4.4) and the following tangent argument].
The original interior/positive-slope hypotheses are retained verbatim. -/
axiom interior_channel (B : Pair) (hs : B.s ∈ Set.Ioo 0 1)
    (hc : 0 < B.c) (hd : 0 < B.d) (hcd : B.c + B.d < 1) :
  B.sstar ≤ B.eta ∧
    (B.sstar = B.eta ↔ B.s =
      Real.sqrt (B.c * (1 - B.c)) /
        (Real.sqrt (B.c * (1 - B.c)) + Real.sqrt (B.d * (1 - B.d))))

end Guo
end BinaryPair
