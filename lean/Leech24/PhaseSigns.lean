import Leech24.PhaseAverage

/-!
# The intended signs and two alternative conventions
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Representatives

/-- Tests 0, 1 and 2 are the original, reversed constant and reversed shift. -/
abbrev Test := Fin 3
def alpha (t : Test) : ℤ := if t = 1 then 1 else -1
def beta (t : Test) : ℤ := if t = 2 then -2 else 2

def testDual (t : Test) (x : Space) (k : Frequencies grid) :=
  phase (⟪x,k.val⟫ + (alpha t:ℝ) * q x) *
    dualWeight coord Z (k.val - (beta t:ℝ) • x)

def testPrimal (t : Test) (x u : Space) :=
  phase ((alpha t:ℝ)*q x) * wave Z (coord.coord ((beta t:ℝ) • x)) (coord.coord (u+x))

def coef := (2:ℂ)⁻¹ * prefactor Z

theorem coef_ne : coef ≠ 0 :=
  mul_ne_zero (inv_ne_zero two_ne_zero) (good_prefactor_ne positive)

theorem primal_sum (t : Test) (x : Space) :
    HasSum (fun k => coef * testDual t x k) (∑' u : grid, testPrimal t x u.val) := by
  obtain ⟨A,he,hv⟩ := volume_grid
  have hh := (he.gaussian positive x ((beta t:ℝ) • x)).mul_left (phase ((alpha t:ℝ)*q x))
  unfold testPrimal
  rw [tsum_mul_left]
  refine hh.congr_fun fun k => ?_
  change _ = phase ((alpha t:ℝ)*q x) * (((volumeFactor A:ℂ)⁻¹ * prefactor Z) *
    (phase ⟪k.val,x⟫ * dualWeight coord Z (k.val - (beta t:ℝ) • x)))
  rw [testDual,phase_add,real_inner_comm k.val x,coef,hv,Complex.ofReal_ofNat]
  ring

theorem normal_primal (x : Space) (u : grid) :
    testPrimal 0 x u.val = gauss (unshift Z) (coord.coord (u.val+x)) := by
  rw [testPrimal,coset_wave coord Z grid_even u x,
    show alpha 0 = -1 by decide,show beta 0 = 2 by decide]
  push_cast
  rw [neg_one_mul,two_smul]

theorem normal_dual (x : Space) (k : Frequencies grid) :
    testDual 0 x k =
      fourierPhase x k.val * dualWeight coord Z (k.val-(x+x)) := by
  rw [testDual,fourierPhase,show alpha 0 = -1 by decide,show beta 0 = 2 by decide]
  push_cast
  rw [neg_one_mul,two_smul,sub_eq_add_neg (⟪x,k.val⟫)]

end
end Leech24.PhaseTest
