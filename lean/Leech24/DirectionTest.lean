import Leech24.NullInsertion

/-!
# Evaluation of the three products of test polynomials on the minimal shell
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

structure DirectionTest where
  a : ℚ
  b : ℚ
  c : ℚ
  k : ℚ

namespace DirectionTest

variable (X : DirectionTest)

def p (y : ℝ) := (X.a:ℝ) + X.b*y + X.c*y^2

def line (y : ℝ) := 1 + X.k*y

def pp (k j : ℕ) :=
  (X.a^2) * axisCoeff j (k+0) +
  (2*X.a*X.b) * axisCoeff j (k+1) +
  (X.b^2+2*X.a*X.c) * axisCoeff j (k+2) +
  (2*X.b*X.c) * axisCoeff j (k+3) +
  (X.c^2) * axisCoeff j (k+4)

theorem pp_eval (b : OB) (hi : d i = 0) (hk : k+j+4 ≤ 5) :
    avg (fun x => (⟪x,b i⟫^2)^k * (X.p (⟪x,b i⟫^2) ^ 2) * quad b d x^j) =
    (X.pp k j:ℝ) * momentQ b d j := by
  trans ((X.a^2 : ℚ):ℝ) * mixedAxis b d i (k+0) j +
      ((2*X.a*X.b : ℚ):ℝ) * mixedAxis b d i (k+1) j +
      ((X.b^2+2*X.a*X.c : ℚ):ℝ) * mixedAxis b d i (k+2) j +
      ((2*X.b*X.c : ℚ):ℝ) * mixedAxis b d i (k+3) j +
      ((X.c^2 : ℚ):ℝ) * mixedAxis b d i (k+4) j
  · unfold mixedAxis
    rw [← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_add,← avg_add,← avg_add,← avg_add]
    apply avg_congr; intro x
    unfold p
    push_cast; ring
  rw [mixedAxis_eval b hi (show k+0+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+1+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+2+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+3+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+4+j ≤ 5 by omega)]
  unfold pp
  push_cast
  ring

def pq (k j : ℕ) :=
  (X.a) * axisCoeff j (k+0) +
  (X.a*X.k+X.b) * axisCoeff j (k+1) +
  (X.b*X.k+X.c) * axisCoeff j (k+2) +
  (X.c*X.k) * axisCoeff j (k+3)

theorem pq_eval (b : OB) (hi : d i = 0) (hk : k+j+3 ≤ 5) :
    avg (fun x => (⟪x,b i⟫^2)^k * (X.p (⟪x,b i⟫^2) * X.line (⟪x,b i⟫^2)) * quad b d x^j) =
    (X.pq k j:ℝ) * momentQ b d j := by
  trans ((X.a : ℚ):ℝ) * mixedAxis b d i (k+0) j +
      ((X.a*X.k+X.b : ℚ):ℝ) * mixedAxis b d i (k+1) j +
      ((X.b*X.k+X.c : ℚ):ℝ) * mixedAxis b d i (k+2) j +
      ((X.c*X.k : ℚ):ℝ) * mixedAxis b d i (k+3) j
  · unfold mixedAxis
    rw [← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_add,← avg_add,← avg_add]
    apply avg_congr; intro x
    unfold p line
    push_cast; ring
  rw [mixedAxis_eval b hi (show k+0+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+1+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+2+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+3+j ≤ 5 by omega)]
  unfold pq
  push_cast
  ring

def qq (k j : ℕ) :=
  (1) * axisCoeff j (k+0) +
  (2*X.k) * axisCoeff j (k+1) +
  (X.k^2) * axisCoeff j (k+2)

theorem qq_eval (b : OB) (hi : d i = 0) (hk : k+j+2 ≤ 5) :
    avg (fun x => (⟪x,b i⟫^2)^k * (X.line (⟪x,b i⟫^2) ^ 2) * quad b d x^j) =
    (X.qq k j:ℝ) * momentQ b d j := by
  trans ((1 : ℚ):ℝ) * mixedAxis b d i (k+0) j +
      ((2*X.k : ℚ):ℝ) * mixedAxis b d i (k+1) j +
      ((X.k^2 : ℚ):ℝ) * mixedAxis b d i (k+2) j
  · unfold mixedAxis
    rw [← avg_mul,← avg_mul,← avg_mul,← avg_add,← avg_add]
    apply avg_congr; intro x
    unfold line
    push_cast; ring
  rw [mixedAxis_eval b hi (show k+0+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+1+j ≤ 5 by omega),
      mixedAxis_eval b hi (show k+2+j ≤ 5 by omega)]
  unfold qq
  push_cast
  ring

end DirectionTest

end
end Leech24.Rigidity
