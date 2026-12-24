import Leech24.PhaseFixedPi

/-!
# A certified disk for one summand
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Enclose

def pArg (u : Enclose.Z) : Enclose.Z := ⟨pNum*u.x,pNum*u.y⟩
def pDiv := pDen*4608*512

def expBall (u : Enclose.Z) : Ball :=
  Input.squares (Jet.approx (pArg u) pDiv Ball.seed 1).point 9

theorem argument_exact (u : Enclose.Z) :
    target pRat u / 512 * pDiv = (pArg u).val := by
  have he : (pDen:ℂ) ≠ 0 := by norm_num [pDen]
  rw [target,pRat,pDiv,arg_val,arg_val,pArg]
  push_cast
  field_simp

theorem expBall_ok (u : Enclose.Z) (h : u.size ≤ 128*4608) :
    (expBall u).Has (Complex.exp (target pRat u)) := by
  have hn : ‖target pRat u / 512‖ ≤ 1 := by
    rw [norm_div]
    have hh := target_norm pRat _ h
    rw [abs_of_pos (by linarith [pBounds.1] : 0 < pRat)] at hh
    norm_num
    linarith only [hh,pBounds.2.1]
  have hp := Jet.point_ok (argument_exact u) (by norm_num [pDiv,pDen]) hn
  have hh := Input.squares_ok hp 9
  rw [show (2:ℂ)^9*(target pRat u/512) = target pRat u by ring] at hh
  exact hh

def termBall (u : Enclose.Z) := (expBall u).enlarge (10^45)

theorem termBall_ok (t : Test) (j l : ℕ) (n m : ℤ)
    (h : (argNum t j l n m).size ≤ 128*4608) :
    (termBall (argNum t j l n m)).Has (scalar t j l n m) := by
  have hu : (argNum t j l n m).x ≤ 0 := by
    change -4*(l:ℤ)*(12*m+n)^2 ≤ 0
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (by decide) (by omega)
  apply (expBall_ok _ h).enlarge
  simpa only [Int.cast_pow,scalar,target] using scaled_exp _ hu h

end
end Leech24.PhaseTest
