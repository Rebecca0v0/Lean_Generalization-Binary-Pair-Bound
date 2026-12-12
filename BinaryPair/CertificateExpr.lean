import BinaryPair.CertificateExponential
import BinaryPair.CertificateSpecial

/-!
# A checked expression evaluator for the analytic certificate

Rational arithmetic is rounded outward at 128 bits. Transcendental nodes use
proved Taylor bounds; logarithm hints are accepted only after inverse-exp
checks. The evaluator returns `none` when a required domain check fails.
Local let bindings permit a generated certificate to share intermediate nodes.
-/
namespace BinaryPair.Certificate

/-- Horner evaluation of the first `n` coefficients, in ascending order. -/
def polynomialInterval (c : ℕ → ℚ) : ℕ → Interval → Interval
  | 0, _ => Interval.rpoint 128 0
  | n + 1, I => (Interval.rpoint 128 (c 0)).radd 128
      (I.rmul 128 (polynomialInterval (fun j => c (j + 1)) n I))

theorem mem_polynomialInterval {I : Interval} {x : ℝ} (hx : I.Mem x)
    (c : ℕ → ℚ) (n : ℕ) :
    (polynomialInterval c n I).Mem
      (∑ j ∈ Finset.range n, (c j : ℝ) * x ^ j) := by
  induction n generalizing c with
  | zero => simpa only [polynomialInterval, Finset.range_zero, Finset.sum_empty,
      Rat.cast_zero] using Interval.mem_rpoint 128 0
  | succ n ih =>
    have h := Interval.mem_radd 128 (Interval.mem_rpoint 128 (c 0))
      (Interval.mem_rmul 128 hx (ih (fun j => c (j + 1))))
    have he : (c 0 : ℝ) + x * (∑ j ∈ Finset.range n, (c (j + 1) : ℝ) * x ^ j) =
        ∑ j ∈ Finset.range (n + 1), (c j : ℝ) * x ^ j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      calc
        _ = x * (∑ j ∈ Finset.range n, (c (j + 1) : ℝ) * x ^ j) + (c 0 : ℝ) :=
          add_comm _ _
        _ = _ := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [pow_succ]
          ring
    rw [he] at h
    exact h

def relativeInterval (kind : RelativeKind) (I : Interval) : Interval :=
  (polynomialInterval (relativeCoeff kind) 97 I).radd 128
    ((⟨-((1 / 2 : ℚ) ^ 96), (1 / 2 : ℚ) ^ 96⟩ : Interval).round 128)

theorem mem_relativeInterval (kind : RelativeKind) {I : Interval} {x : ℝ}
    (hx : I.Mem x) (hbound : I.AbsBound (1 / 2)) :
    (relativeInterval kind I).Mem (relativeFunction kind x) := by
  have habs : |x| ≤ (1 / 2 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      Interval.abs_le_of_mem hx hbound
  have he := relativeFunction_error kind 96 habs
  have herror : (⟨-((1 / 2 : ℚ) ^ 96), (1 / 2 : ℚ) ^ 96⟩ : Interval).Mem
      (relativeFunction kind x -
        ∑ j ∈ Finset.range 97, (relativeCoeff kind j : ℝ) * x ^ j) := by
    have h := abs_le.mp he
    constructor
    · simpa only [Rat.cast_neg] using h.1
    · exact h.2
  have h := Interval.mem_radd 128
    (mem_polynomialInterval hx (relativeCoeff kind) 97)
    (Interval.mem_round 128 herror)
  convert h using 1
  ring

inductive Expr where
  | var (index : ℕ)
  | const (value : ℚ)
  | add (left right : Expr)
  | neg (arg : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)
  | div (left right : Expr)
  | natpow (arg : Expr) (exponent : ℕ)
  | exp (arg : Expr)
  | log (hint : Interval) (arg : Expr)
  | relative (kind : RelativeKind) (arg : Expr)
  | letE (index : ℕ) (value body : Expr)

namespace Expr

noncomputable def denote (env : ℕ → ℝ) : Expr → ℝ
  | .var n => env n
  | .const q => q
  | .add e f => denote env e + denote env f
  | .neg e => -denote env e
  | .sub e f => denote env e - denote env f
  | .mul e f => denote env e * denote env f
  | .div e f => denote env e / denote env f
  | .natpow e n => denote env e ^ n
  | .exp e => Real.exp (denote env e)
  | .log _ e => Real.log (denote env e)
  | .relative kind e => relativeFunction kind (denote env e)
  | .letE n value body => denote (Function.update env n (denote env value)) body

def eval (env : ℕ → Interval) : Expr → Option Interval
  | .var n => some (env n)
  | .const q => some (Interval.rpoint 128 q)
  | .add e f => do
      let I ← eval env e
      let J ← eval env f
      pure (I.radd 128 J)
  | .neg e => do
      let I ← eval env e
      pure (I.rneg 128)
  | .sub e f => do
      let I ← eval env e
      let J ← eval env f
      pure (I.rsub 128 J)
  | .mul e f => do
      let I ← eval env e
      let J ← eval env f
      pure (I.rmul 128 J)
  | .div e f => do
      let I ← eval env e
      let J ← eval env f
      if J.AvoidsZero then some (I.rdiv 128 J) else none
  | .natpow e n => do
      let I ← eval env e
      pure (I.rpow 128 n)
  | .exp e => do
      let I ← eval env e
      if |I.lo| ≤ 8 ∧ |I.hi| ≤ 8 then some (expInterval I) else none
  | .log hint e => do
      let I ← eval env e
      if LogHintValid I hint then some hint else none
  | .relative kind e => do
      let I ← eval env e
      if I.AbsBound (1 / 2) then some (relativeInterval kind I) else none
  | .letE n value body => do
      let I ← eval env value
      eval (Function.update env n I) body

private theorem checked_some {p : Prop} [Decidable p] {I J : Interval} :
    (if p then some I else none) = some J ↔ p ∧ I = J := by
  by_cases h : p <;> simp [h]

/-- Successful evaluation encloses the actual real expression. The only
hypothesis on input intervals is that they contain the actual input values.
Every domain check performed by `eval` is recovered from its successful result. -/
theorem eval_sound {e : Expr} {env : ℕ → Interval} {values : ℕ → ℝ}
    (henv : ∀ n, (env n).Mem (values n)) {I : Interval}
    (h : eval env e = some I) : I.Mem (denote values e) := by
  induction e generalizing env values I <;>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      checked_some, Option.some.injEq] at h
  case var n =>
    subst I
    exact henv n
  case const q =>
    subst I
    exact Interval.mem_rpoint 128 q
  case add e f ihe ihf =>
    obtain ⟨E, he, F, hf, rfl⟩ := h
    exact Interval.mem_radd 128 (ihe henv he) (ihf henv hf)
  case neg e ihe =>
    obtain ⟨E, he, rfl⟩ := h
    exact Interval.mem_rneg 128 (ihe henv he)
  case sub e f ihe ihf =>
    obtain ⟨E, he, F, hf, rfl⟩ := h
    exact Interval.mem_rsub 128 (ihe henv he) (ihf henv hf)
  case mul e f ihe ihf =>
    obtain ⟨E, he, F, hf, rfl⟩ := h
    exact Interval.mem_rmul 128 (ihe henv he) (ihf henv hf)
  case div e f ihe ihf =>
    obtain ⟨E, he, F, hf, hF, rfl⟩ := h
    exact Interval.mem_rdiv 128 (ihe henv he) (ihf henv hf) hF
  case natpow e n ihe =>
    obtain ⟨E, he, rfl⟩ := h
    exact Interval.mem_rpow 128 (ihe henv he) n
  case exp e ihe =>
    obtain ⟨E, he, hE, rfl⟩ := h
    exact mem_expInterval (ihe henv he) hE.1 hE.2
  case log hint e ihe =>
    obtain ⟨E, he, hE, rfl⟩ := h
    exact mem_logHint (ihe henv he) hE
  case relative kind e ihe =>
    obtain ⟨E, he, hE, rfl⟩ := h
    exact mem_relativeInterval kind (ihe henv he) hE
  case letE n value body ihvalue ihbody =>
    obtain ⟨E, he, hb⟩ := h
    have hnew : ∀ j, (Function.update env n E j).Mem
        (Function.update values n (denote values value) j) := by
      intro j
      by_cases hj : j = n
      · subst j
        simpa only [Function.update_self] using ihvalue henv he
      · simpa [Function.update, hj] using henv j
    exact ihbody hnew hb

/-- A requested output interval is checked by a finite rational comparison
after successful evaluation, so rounded exported endpoints can be widened. -/
def Checks (env : ℕ → Interval) (e : Expr) (out : Interval) : Prop :=
  match eval env e with
  | none => False
  | some I => I.Subset out

instance (env : ℕ → Interval) (e : Expr) (out : Interval) :
    Decidable (Checks env e out) := by
  unfold Checks
  cases eval env e <;> infer_instance

theorem checks_sound {env : ℕ → Interval} {values : ℕ → ℝ} {e : Expr} {out : Interval}
    (henv : ∀ n, (env n).Mem (values n)) (h : Checks env e out) :
    out.Mem (denote values e) := by
  cases he : eval env e with
  | none => simp [Checks, he] at h
  | some I =>
    have hs : I.Subset out := by simpa only [Checks, he] using h
    exact Interval.mem_widen (eval_sound henv he) hs

theorem negative_of_checks {env : ℕ → Interval} {values : ℕ → ℝ} {e : Expr}
    {out : Interval} (henv : ∀ n, (env n).Mem (values n))
    (h : Checks env e out) (hneg : out.hi < 0) : denote values e < 0 := by
  have hhi : (out.hi : ℝ) < 0 := by exact_mod_cast hneg
  exact (checks_sound henv h).2.trans_lt hhi

theorem positive_of_checks {env : ℕ → Interval} {values : ℕ → ℝ} {e : Expr}
    {out : Interval} (henv : ∀ n, (env n).Mem (values n))
    (h : Checks env e out) (hpos : 0 < out.lo) : 0 < denote values e := by
  have hlo : (0 : ℝ) < out.lo := by exact_mod_cast hpos
  exact hlo.trans_le (checks_sound henv h).1

end Expr
end BinaryPair.Certificate
