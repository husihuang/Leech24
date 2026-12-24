import Leech24.PhaseAverage

/-!
# The reduced representatives used by the phase diagnostic
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def eZ (h i : Ax) : ℤ := if i=h then 1 else 0
def raw (x : X) (i : Ax) : ℤ :=
  x.1.val * (6*(eZ 0 i+eZ 1 i)+12*eZ 23 i) +
  x.2.1.val * (6*(eZ 1 i+eZ 2 i)) +
  x.2.2.1.val * (3*(eZ 3 i+eZ 4 i)+6*eZ 23 i) +
  x.2.2.2.val * (4*(eZ 3 i+eZ 5 i))

theorem axis_eval (h i : Ax) : basisVec h i = (eZ h i:ℝ) := by simp [basis_at,eZ]

theorem raw_eval (x : X) (i : Ax) : rep x i = (raw x i:ℝ)/12 := by
  simp only [rep,a,b,c,d,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,axis_eval,raw]
  push_cast
  ring

def nearest (x : X) (i : Ax) := (raw x i+6)/12
def shift (x : X) : ZVec := nearest x - (tot (nearest x)%2) • unitZ 23
def num (x : X) (i : Ax) := raw x i - 12 * shift x i
def point (x : X) := rep x - iv (shift x)

theorem shift_grid (x : X) : iv (shift x) ∈ grid := by
  rw [iv_grid,shift,map_sub,map_zsmul,tot_unitZ,smul_eq_mul,mul_one]
  omega

theorem point_eval (x : X) (i : Ax) : point x i = (num x i:ℝ)/12 := by
  simp only [point,num,PiLp.sub_apply,raw_eval,iv_at]
  push_cast
  ring

theorem diagonal_eval (i : Ax) : diagonal i = ((7+(triple.symm i).2.val:ℕ):ℝ)/8 := by
  simp [diagonal,eigen]

def level (i : Ax) := 7 + (triple.symm i).2.val

theorem level_bounds (i : Ax) : 7 ≤ level i ∧ level i ≤ 9 := by
  unfold level
  omega

end
end Leech24.PhaseTest
