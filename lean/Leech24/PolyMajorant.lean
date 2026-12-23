import Leech24.Equation9
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomials with an absolute coefficient majorant
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

def Covers (A P : ℤ[X]) := ∀ k, |P.coeff k| ≤ A.coeff k

theorem Covers.nn (h : Covers A P) (k : ℕ) : 0 ≤ A.coeff k :=
  (abs_nonneg _).trans (h k)

theorem Covers.plus (h : Covers A P) (g : Covers B Q) : Covers (A+B) (P+Q) := by
  intro i
  rw [coeff_add,coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h i) (g i))

theorem Covers.minus (h : Covers A P) (g : Covers B Q) : Covers (A+B) (P-Q) := by
  intro i
  rw [coeff_add,coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (h i) (g i))

theorem Covers.times (h : Covers A P) (g : Covers B Q) : Covers (A*B) (P*Q) := by
  intro i
  rw [coeff_mul,coeff_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_mul]
  exact mul_le_mul (h _) (g _) (abs_nonneg _) (h.nn _)

theorem Covers.atom (x : ℤ) : Covers (C |x|) (C x) := by
  intro i
  rw [coeff_C,coeff_C]
  split <;> simp

theorem Covers.unit : Covers 1 1 := by simpa using Covers.atom 1

theorem Covers.variable : Covers X X := by
  intro i
  rw [coeff_X]
  split <;> simp

theorem Covers.power (h : Covers A P) (n : ℕ) : Covers (A^n) (P^n) := by
  induction n with
  | zero => simpa using Covers.unit
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.times h

theorem Covers.coeff_le (h : Covers A P) (n : ℕ) : |P.coeff n| ≤ A.eval 1 := by
  apply (h n).trans
  rw [eval_eq_sum_range' (n := A.natDegree+n+1) (by omega)]
  simp only [one_pow,mul_one]
  exact Finset.single_le_sum (f := A.coeff) (fun i _ => h.nn i) (Finset.mem_range.mpr (by omega))

end
end Leech24.Cert
