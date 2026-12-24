import Leech24.PhaseSigns
import Leech24.PhaseEntries
import Leech24.ExponentialPoint

/-!
# Integral numerators for one-dimensional Gaussian terms
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def argNum (t : Test) (j l : ℕ) (n m : ℤ) : Enclose.Z :=
  let M := 12*m + n
  ⟨-4*(l:ℤ)*M^2,
    (7*(l:ℤ)-64)*M^2 + 64*alpha t*n^2 + 64*beta t*n*M + 4608*(j:ℤ)*m⟩

def scalar (t : Test) (j l : ℕ) (n m : ℤ) :=
  Complex.exp ((pi:ℂ) * (argNum t j l n m).val / 4608)

theorem arg_val (u : Enclose.Z) : u.val = (u.x:ℂ)+(u.y:ℂ)*I := by
  apply Complex.ext <;> simp

theorem scalar_formula (t : Test) (j l : ℕ) (n m : ℤ) :
    scalar t j l n m =
      phase ((alpha t:ℝ)*((n:ℝ)/12)^2) *
      (phase (((beta t:ℝ)*(n:ℝ)/12)*((m:ℝ)+n/12)) *
      Complex.exp (-((pi:ℂ)*factor (l/8)) * (((m:ℝ)+n/12:ℝ):ℂ)^2)) *
      phase ((j:ℝ)*m/2) := by
  simp only [phase,← Complex.exp_add,scalar,arg_val]
  congr 1
  simp only [argNum,factor]
  push_cast
  ring

theorem scalar_norm (t : Test) (j l : ℕ) (n m : ℤ) :
    ‖scalar t j l n m‖ = Real.exp (-pi * ((l:ℝ)/8) * ((m:ℝ)+n/12)^2) := by
  rw [scalar,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,argNum]
  ring

theorem diag_entry (i : Ax) : Z i = (pi:ℂ)*factor (level i/8) := by
  rw [Z,Gaussian.spectrum,diagonal_eval,factor,level]
  push_cast
  ring

end
end Leech24.PhaseTest
