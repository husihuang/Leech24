import Leech24.PairedEuler

/-!
# The order-eleven Laguerre polynomials and their derivative
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}

/-- n! times L_n^(11)(2X), with the argument X left unscaled. -/
def family : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 12 - 2*X
  | n+2 => (2*((n:ℝ[X])+1)+12-2*X)*family (n+1) -
      ((n:ℝ[X])+1)*((n:ℝ[X])+12)*family n

theorem raise (n : ℕ) :
    X*derivative (family n) = family (n+1) - ((n:ℝ[X])+12-2*X)*family n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [family]
  | one => norm_num [family,derivative_sub]; ring
  | more n h k =>
    have hk := k
    simp only [Nat.cast_add,Nat.cast_one,family] at hk
    simp only [family]
    simp only [derivative_sub,derivative_add,derivative_mul,derivative_X,derivative_natCast,
      derivative_ofNat,derivative_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linear_combination
      (2*((n:ℝ[X])+1)+12-2*X) * hk - ((n:ℝ[X])+1)*((n:ℝ[X])+12) * h

end
end Leech24.Laguerre
