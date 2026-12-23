import Leech24.IntervalChain

/-!
# Integral input data for both polynomials in a Laguerre pair
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
open Laguerre Intermediate

structure PairData where
  w : List ℤ
  p : List ℤ
  h : List ℤ
  d : ℤ

namespace PairData
open Code
variable {A : PairData} {n : ℕ}

def checks (A : PairData) (n : ℕ) : Bool :=
  let r := radix n
  let X := Code.var r
  decide (0 < A.d) && agree r (X.polynomial A.w) (X.horner A.p) &&
    agree r (X.polynomial (twist 0 A.w)) (X.horner A.h)

def primal (A : PairData) := C (A.d:ℝ)⁻¹ * blend 0 A.w
def dual (A : PairData) := C (A.d:ℝ)⁻¹ * blend 0 (twist 0 A.w)
def P (A : PairData) (x : ℝ) := series x A.p / A.d
def H (A : PairData) (x : ℝ) := series x A.h / A.d

theorem paired (A : PairData) : Paired A.primal A.dual :=
  (blend_paired 0 A.w).mul _

structure Valid (A : PairData) : Prop where
  pos : 0 < A.d
  left : ∀ x, A.primal.eval (p₀*x) = A.P x
  right : ∀ x, A.dual.eval (p₀*x) = A.H x

theorem verified (h : A.checks n = true) : A.Valid := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
  have hv := Models.var (radix n)
  refine ⟨h.1.1,fun x => ?_,fun x => ?_⟩
  · have he := (hv.polynomial A.w).equal (hv.horner A.p) h.1.2 x
    rw [primal,eval_mul,eval_C,P,← he,evalAt,div_eq_inv_mul]
  have he := (hv.polynomial (twist 0 A.w)).equal (hv.horner A.h) h.2 x
  rw [dual,eval_mul,eval_C,H,← he,evalAt,div_eq_inv_mul]

theorem Valid.cpos (h : A.Valid) : 0 < (A.d:ℝ) := Int.cast_pos.mpr h.pos

theorem Valid.phi (h : A.Valid) (x : ℝ) :
    Laguerre.phi A.primal x = A.P x * Real.exp (-(p₀*x)) := by
  rw [Laguerre.phi,Laguerre.value,h.left]

theorem Valid.left0 (h : A.Valid) : A.primal.eval 0 = A.P 0 := by simpa using h.left 0
theorem Valid.right0 (h : A.Valid) : A.dual.eval 0 = A.H 0 := by simpa using h.right 0

def P0 (A : PairData) : ℚ := (A.p.headD 0:ℚ)/A.d
def H0 (A : PairData) : ℚ := (A.h.headD 0:ℚ)/A.d

theorem series_zero (l : List ℤ) : series 0 l = (l.headD 0:ℝ) := by
  cases l <;> simp [series]

theorem real_P0 (A : PairData) : (A.P0:ℝ) = A.P 0 := by simp [P0,P,series_zero]
theorem real_H0 (A : PairData) : (A.H0:ℝ) = A.H 0 := by simp [H0,H,series_zero]

end PairData

end
end Leech24.Cert
