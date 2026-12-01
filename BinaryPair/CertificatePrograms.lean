import BinaryPair.CertificateExpr
import BinaryPair.CertificateFormula

/-! Generated arithmetic programs. Hints affect checked interval evaluation,
but never the real denotation of a program. No Lean execution was performed. -/
namespace BinaryPair.Certificate
set_option maxRecDepth 32768

def sqrtTwoInterval : Interval := ⟨(240615969168004511545033772477625056927 / 170141183460469231731687303715884105728), (481231938336009023090067544955250113855 / 340282366920938463463374607431768211456)⟩

theorem sqrtTwoInterval_sound : sqrtTwoInterval.Mem (Real.sqrt 2) := by
  have hlo0 : (0 : ℝ) ≤ (sqrtTwoInterval.lo : ℝ) := by norm_num [sqrtTwoInterval]
  have hhi0 : (0 : ℝ) ≤ (sqrtTwoInterval.hi : ℝ) := by norm_num [sqrtTwoInterval]
  have hlo : (sqrtTwoInterval.lo : ℝ) ^ 2 ≤ 2 := by norm_num [sqrtTwoInterval]
  have hhi : (2 : ℝ) ≤ (sqrtTwoInterval.hi : ℝ) ^ 2 := by norm_num [sqrtTwoInterval]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

def parameterQ : Interval := (Interval.rpoint 128 1).rdiv 128 sqrtTwoInterval
def parameterR : Interval := (Interval.rpoint 128 1).rsub 128 parameterQ
def parameterP : Interval := parameterR.rdiv 128 (Interval.rpoint 128 2)

theorem parameterQ_sound : parameterQ.Mem (1 / Real.sqrt 2) := by
  exact Interval.mem_rdiv 128 (by simpa using Interval.mem_rpoint 128 1)
    sqrtTwoInterval_sound (by norm_num [Interval.AvoidsZero, sqrtTwoInterval])

theorem parameterR_sound : parameterR.Mem counterexampleR := by
  simpa only [counterexampleR, Rat.cast_one] using
    Interval.mem_rsub 128 (Interval.mem_rpoint 128 1) parameterQ_sound

theorem parameterP_sound : parameterP.Mem counterexampleP := by
  simpa only [counterexampleP, Rat.cast_ofNat] using
    Interval.mem_rdiv 128 parameterR_sound (Interval.mem_rpoint 128 2)
      (by decide : (Interval.rpoint 128 2).AvoidsZero)

noncomputable def realEnv (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => 1 / Real.sqrt 2
  | 2 => counterexampleP
  | _ => counterexampleR

def intervalEnv (A : Interval) : ℕ → Interval
  | 0 => A.round 128
  | 1 => parameterQ
  | 2 => parameterP
  | _ => parameterR

theorem intervalEnv_sound {A : Interval} {a : ℝ} (ha : A.Mem a) :
    ∀ n, (intervalEnv A n).Mem (realEnv a n) := by
  intro n
  match n with
  | 0 => exact Interval.mem_round 128 ha
  | 1 => exact parameterQ_sound
  | 2 => exact parameterP_sound
  | n + 3 => exact parameterR_sound

def directDerivativeProgram (hints : List Interval) : Expr :=
  .letE 4 (.const 1) <|
  .letE 5 (.const 2) <|
  .letE 6 (.log (hints.getD 0 (Interval.point 0)) (.var 5)) <|
  .letE 7 (.sub (.var 0) (.var 4)) <|
  .letE 8 (.sub (.var 4) (.var 2)) <|
  .letE 9 (.log (hints.getD 1 (Interval.point 0)) (.var 2)) <|
  .letE 10 (.log (hints.getD 2 (Interval.point 0)) (.var 8)) <|
  .letE 11 (.mul (.var 0) (.var 9)) <|
  .letE 12 (.exp (.var 11)) <|
  .letE 13 (.mul (.var 0) (.var 10)) <|
  .letE 14 (.exp (.var 13)) <|
  .letE 15 (.add (.var 12) (.var 14)) <|
  .letE 16 (.log (hints.getD 3 (Interval.point 0)) (.var 15)) <|
  .letE 17 (.log (hints.getD 4 (Interval.point 0)) (.var 0)) <|
  .letE 18 (.mul (.var 6) (.var 7)) <|
  .letE 19 (.div (.var 17) (.var 18)) <|
  .letE 20 (.mul (.var 19) (.var 16)) <|
  .letE 21 (.exp (.var 20)) <|
  .letE 22 (.mul (.var 12) (.var 9)) <|
  .letE 23 (.mul (.var 14) (.var 10)) <|
  .letE 24 (.add (.var 22) (.var 23)) <|
  .letE 25 (.div (.var 24) (.var 15)) <|
  .letE 26 (.mul (.var 0) (.var 17)) <|
  .letE 27 (.sub (.var 7) (.var 26)) <|
  .letE 28 (.mul (.var 27) (.var 16)) <|
  .letE 29 (.div (.var 28) (.var 18)) <|
  .letE 30 (.mul (.var 26) (.var 25)) <|
  .letE 31 (.div (.var 30) (.var 6)) <|
  .letE 32 (.add (.var 29) (.var 31)) <|
  .letE 33 (.sub (.var 4) (.var 32)) <|
  .letE 34 (.mul (.var 21) (.var 33)) <|
  .letE 35 (.sub (.var 34) (.var 4)) <|
  .letE 36 (.natpow (.var 7) 2) <|
  .letE 37 (.div (.var 35) (.var 36)) <|
  .letE 38 (.sub (.var 4) (.var 3)) <|
  .letE 39 (.log (hints.getD 5 (Interval.point 0)) (.var 3)) <|
  .letE 40 (.log (hints.getD 6 (Interval.point 0)) (.var 38)) <|
  .letE 41 (.mul (.var 0) (.var 39)) <|
  .letE 42 (.exp (.var 41)) <|
  .letE 43 (.mul (.var 0) (.var 40)) <|
  .letE 44 (.exp (.var 43)) <|
  .letE 45 (.add (.var 42) (.var 44)) <|
  .letE 46 (.log (hints.getD 7 (Interval.point 0)) (.var 45)) <|
  .letE 47 (.mul (.var 19) (.var 46)) <|
  .letE 48 (.exp (.var 47)) <|
  .letE 49 (.mul (.var 42) (.var 39)) <|
  .letE 50 (.mul (.var 44) (.var 40)) <|
  .letE 51 (.add (.var 49) (.var 50)) <|
  .letE 52 (.div (.var 51) (.var 45)) <|
  .letE 53 (.mul (.var 27) (.var 46)) <|
  .letE 54 (.div (.var 53) (.var 18)) <|
  .letE 55 (.mul (.var 26) (.var 52)) <|
  .letE 56 (.div (.var 55) (.var 6)) <|
  .letE 57 (.add (.var 54) (.var 56)) <|
  .letE 58 (.sub (.var 4) (.var 57)) <|
  .letE 59 (.mul (.var 48) (.var 58)) <|
  .letE 60 (.sub (.var 59) (.var 4)) <|
  .letE 61 (.div (.var 60) (.var 36)) <|
  .letE 62 (.mul (.var 1) (.var 61)) <|
  .letE 63 (.sub (.var 37) (.var 62)) <|
  .var 63

def regularDerivativeProgram (hints : List Interval) : Expr :=
  .letE 4 (.const 1) <|
  .letE 5 (.const 2) <|
  .letE 6 (.log (hints.getD 0 (Interval.point 0)) (.var 5)) <|
  .letE 7 (.sub (.var 0) (.var 4)) <|
  .letE 8 (.sub (.var 4) (.var 2)) <|
  .letE 9 (.log (hints.getD 1 (Interval.point 0)) (.var 2)) <|
  .letE 10 (.log (hints.getD 2 (Interval.point 0)) (.var 8)) <|
  .letE 11 (.mul (.var 7) (.var 9)) <|
  .letE 12 (.mul (.var 7) (.var 10)) <|
  .letE 13 (.mul (.var 2) (.var 9)) <|
  .letE 14 (.relative .expRel (.var 11)) <|
  .letE 15 (.mul (.var 13) (.var 14)) <|
  .letE 16 (.mul (.var 8) (.var 10)) <|
  .letE 17 (.relative .expRel (.var 12)) <|
  .letE 18 (.mul (.var 16) (.var 17)) <|
  .letE 19 (.add (.var 15) (.var 18)) <|
  .letE 20 (.relative .logRel (.var 7)) <|
  .letE 21 (.mul (.var 7) (.var 19)) <|
  .letE 22 (.relative .logRel (.var 21)) <|
  .letE 23 (.mul (.var 20) (.var 19)) <|
  .letE 24 (.mul (.var 23) (.var 22)) <|
  .letE 25 (.div (.var 24) (.var 6)) <|
  .letE 26 (.mul (.var 7) (.var 25)) <|
  .letE 27 (.relative .expRel (.var 26)) <|
  .letE 28 (.add (.var 4) (.var 7)) <|
  .letE 29 (.natpow (.var 9) 2) <|
  .letE 30 (.mul (.var 2) (.var 29)) <|
  .letE 31 (.relative .expRelPrime (.var 11)) <|
  .letE 32 (.mul (.var 30) (.var 31)) <|
  .letE 33 (.natpow (.var 10) 2) <|
  .letE 34 (.mul (.var 8) (.var 33)) <|
  .letE 35 (.relative .expRelPrime (.var 12)) <|
  .letE 36 (.mul (.var 34) (.var 35)) <|
  .letE 37 (.add (.var 32) (.var 36)) <|
  .letE 38 (.relative .logRelPrime (.var 7)) <|
  .letE 39 (.mul (.var 38) (.var 19)) <|
  .letE 40 (.mul (.var 39) (.var 22)) <|
  .letE 41 (.mul (.var 20) (.var 37)) <|
  .letE 42 (.mul (.var 41) (.var 22)) <|
  .letE 43 (.add (.var 40) (.var 42)) <|
  .letE 44 (.relative .logRelPrime (.var 21)) <|
  .letE 45 (.mul (.var 23) (.var 44)) <|
  .letE 46 (.mul (.var 7) (.var 37)) <|
  .letE 47 (.add (.var 19) (.var 46)) <|
  .letE 48 (.mul (.var 45) (.var 47)) <|
  .letE 49 (.add (.var 43) (.var 48)) <|
  .letE 50 (.div (.var 49) (.var 6)) <|
  .letE 51 (.mul (.var 28) (.var 50)) <|
  .letE 52 (.add (.var 25) (.var 51)) <|
  .letE 53 (.neg (.var 52)) <|
  .letE 54 (.mul (.var 53) (.var 27)) <|
  .letE 55 (.mul (.var 28) (.var 25)) <|
  .letE 56 (.relative .expRelPrime (.var 26)) <|
  .letE 57 (.mul (.var 55) (.var 56)) <|
  .letE 58 (.mul (.var 7) (.var 50)) <|
  .letE 59 (.add (.var 25) (.var 58)) <|
  .letE 60 (.mul (.var 57) (.var 59)) <|
  .letE 61 (.sub (.var 54) (.var 60)) <|
  .letE 62 (.sub (.var 4) (.var 3)) <|
  .letE 63 (.log (hints.getD 3 (Interval.point 0)) (.var 3)) <|
  .letE 64 (.log (hints.getD 4 (Interval.point 0)) (.var 62)) <|
  .letE 65 (.mul (.var 7) (.var 63)) <|
  .letE 66 (.mul (.var 7) (.var 64)) <|
  .letE 67 (.mul (.var 3) (.var 63)) <|
  .letE 68 (.relative .expRel (.var 65)) <|
  .letE 69 (.mul (.var 67) (.var 68)) <|
  .letE 70 (.mul (.var 62) (.var 64)) <|
  .letE 71 (.relative .expRel (.var 66)) <|
  .letE 72 (.mul (.var 70) (.var 71)) <|
  .letE 73 (.add (.var 69) (.var 72)) <|
  .letE 74 (.mul (.var 7) (.var 73)) <|
  .letE 75 (.relative .logRel (.var 74)) <|
  .letE 76 (.mul (.var 20) (.var 73)) <|
  .letE 77 (.mul (.var 76) (.var 75)) <|
  .letE 78 (.div (.var 77) (.var 6)) <|
  .letE 79 (.mul (.var 7) (.var 78)) <|
  .letE 80 (.relative .expRel (.var 79)) <|
  .letE 81 (.natpow (.var 63) 2) <|
  .letE 82 (.mul (.var 3) (.var 81)) <|
  .letE 83 (.relative .expRelPrime (.var 65)) <|
  .letE 84 (.mul (.var 82) (.var 83)) <|
  .letE 85 (.natpow (.var 64) 2) <|
  .letE 86 (.mul (.var 62) (.var 85)) <|
  .letE 87 (.relative .expRelPrime (.var 66)) <|
  .letE 88 (.mul (.var 86) (.var 87)) <|
  .letE 89 (.add (.var 84) (.var 88)) <|
  .letE 90 (.mul (.var 38) (.var 73)) <|
  .letE 91 (.mul (.var 90) (.var 75)) <|
  .letE 92 (.mul (.var 20) (.var 89)) <|
  .letE 93 (.mul (.var 92) (.var 75)) <|
  .letE 94 (.add (.var 91) (.var 93)) <|
  .letE 95 (.relative .logRelPrime (.var 74)) <|
  .letE 96 (.mul (.var 76) (.var 95)) <|
  .letE 97 (.mul (.var 7) (.var 89)) <|
  .letE 98 (.add (.var 73) (.var 97)) <|
  .letE 99 (.mul (.var 96) (.var 98)) <|
  .letE 100 (.add (.var 94) (.var 99)) <|
  .letE 101 (.div (.var 100) (.var 6)) <|
  .letE 102 (.mul (.var 28) (.var 101)) <|
  .letE 103 (.add (.var 78) (.var 102)) <|
  .letE 104 (.neg (.var 103)) <|
  .letE 105 (.mul (.var 104) (.var 80)) <|
  .letE 106 (.mul (.var 28) (.var 78)) <|
  .letE 107 (.relative .expRelPrime (.var 79)) <|
  .letE 108 (.mul (.var 106) (.var 107)) <|
  .letE 109 (.mul (.var 7) (.var 101)) <|
  .letE 110 (.add (.var 78) (.var 109)) <|
  .letE 111 (.mul (.var 108) (.var 110)) <|
  .letE 112 (.sub (.var 105) (.var 111)) <|
  .letE 113 (.mul (.var 1) (.var 112)) <|
  .letE 114 (.sub (.var 61) (.var 113)) <|
  .var 114

def valueProgram (hints : List Interval) : Expr :=
  .letE 4 (.const 1) <|
  .letE 5 (.const 2) <|
  .letE 6 (.log (hints.getD 0 (Interval.point 0)) (.var 5)) <|
  .letE 7 (.sub (.var 0) (.var 4)) <|
  .letE 8 (.sub (.var 4) (.var 2)) <|
  .letE 9 (.log (hints.getD 1 (Interval.point 0)) (.var 2)) <|
  .letE 10 (.log (hints.getD 2 (Interval.point 0)) (.var 8)) <|
  .letE 11 (.mul (.var 7) (.var 9)) <|
  .letE 12 (.mul (.var 7) (.var 10)) <|
  .letE 13 (.mul (.var 2) (.var 9)) <|
  .letE 14 (.relative .expRel (.var 11)) <|
  .letE 15 (.mul (.var 13) (.var 14)) <|
  .letE 16 (.mul (.var 8) (.var 10)) <|
  .letE 17 (.relative .expRel (.var 12)) <|
  .letE 18 (.mul (.var 16) (.var 17)) <|
  .letE 19 (.add (.var 15) (.var 18)) <|
  .letE 20 (.relative .logRel (.var 7)) <|
  .letE 21 (.mul (.var 7) (.var 19)) <|
  .letE 22 (.relative .logRel (.var 21)) <|
  .letE 23 (.mul (.var 20) (.var 19)) <|
  .letE 24 (.mul (.var 23) (.var 22)) <|
  .letE 25 (.div (.var 24) (.var 6)) <|
  .letE 26 (.mul (.var 7) (.var 25)) <|
  .letE 27 (.relative .expRel (.var 26)) <|
  .letE 28 (.add (.var 4) (.var 7)) <|
  .letE 29 (.mul (.var 28) (.var 25)) <|
  .letE 30 (.mul (.var 29) (.var 27)) <|
  .letE 31 (.neg (.var 30)) <|
  .letE 32 (.sub (.var 4) (.var 3)) <|
  .letE 33 (.log (hints.getD 3 (Interval.point 0)) (.var 3)) <|
  .letE 34 (.log (hints.getD 4 (Interval.point 0)) (.var 32)) <|
  .letE 35 (.mul (.var 7) (.var 33)) <|
  .letE 36 (.mul (.var 7) (.var 34)) <|
  .letE 37 (.mul (.var 3) (.var 33)) <|
  .letE 38 (.relative .expRel (.var 35)) <|
  .letE 39 (.mul (.var 37) (.var 38)) <|
  .letE 40 (.mul (.var 32) (.var 34)) <|
  .letE 41 (.relative .expRel (.var 36)) <|
  .letE 42 (.mul (.var 40) (.var 41)) <|
  .letE 43 (.add (.var 39) (.var 42)) <|
  .letE 44 (.mul (.var 7) (.var 43)) <|
  .letE 45 (.relative .logRel (.var 44)) <|
  .letE 46 (.mul (.var 20) (.var 43)) <|
  .letE 47 (.mul (.var 46) (.var 45)) <|
  .letE 48 (.div (.var 47) (.var 6)) <|
  .letE 49 (.mul (.var 7) (.var 48)) <|
  .letE 50 (.relative .expRel (.var 49)) <|
  .letE 51 (.mul (.var 28) (.var 48)) <|
  .letE 52 (.mul (.var 51) (.var 50)) <|
  .letE 53 (.neg (.var 52)) <|
  .letE 54 (.mul (.var 1) (.var 53)) <|
  .letE 55 (.sub (.var 31) (.var 54)) <|
  .var 55

def derivativeProgram (regular : Bool) (hints : List Interval) : Expr :=
  if regular then regularDerivativeProgram hints else directDerivativeProgram hints

theorem directDerivativeProgram_denote (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (directDerivativeProgram hints) = excessDirectPrime a := by
  norm_num [directDerivativeProgram, Expr.denote, realEnv, Function.update_apply,
    excessDirectPrime, psiDirectPrime, directPower, directExponent, powerSum,
    meanLog, powerSumPrime] <;> ring

theorem regularDerivativeProgram_denote (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (regularDerivativeProgram hints) = excessRegularPrime a := by
  norm_num [regularDerivativeProgram, Expr.denote, realEnv, Function.update_apply,
    excessRegularPrime, psiRegularPrime, regularV, regularVPrime, regularT,
    regularTPrime, exprel, exprelPrime, log1prel, log1prelPrime] <;> ring

theorem derivativeProgram_denote (regular : Bool) (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (derivativeProgram regular hints) =
      if regular then excessRegularPrime a else excessDirectPrime a := by
  cases regular <;> simp [derivativeProgram,
    directDerivativeProgram_denote, regularDerivativeProgram_denote]

theorem valueProgram_denote (hints : List Interval) (a : ℝ) :
    Expr.denote (realEnv a) (valueProgram hints) = excessRegular a := by
  norm_num [valueProgram, Expr.denote, realEnv, Function.update_apply,
    excessRegular, psiRegular, regularV, regularT,
    exprel, log1prel] <;> ring

end BinaryPair.Certificate
