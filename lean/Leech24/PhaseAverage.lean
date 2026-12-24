import Leech24.PhaseWalsh
import Leech24.PhaseTriangle

/-!
# Cancellation after the eight translations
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

theorem coord_apply (x : Space) (i : Ax) : coord.coord x i = x i :=
  EuclideanSpace.basisFun_repr _ _ _ _

theorem permutes_Z (i : Ax) : dual Z (Equiv.swap 1 7 i) = dual Z i := by
  have hm : ∀ i : Ax, (triple.symm (Equiv.swap 1 7 i)).2 = (triple.symm i).2 := by
    decide
  simp only [dual,Z,Gaussian.spectrum,diagonal,hm]

theorem permutes_coord (i : Ax) :
    coord.coord (freq 1).val (Equiv.swap 1 7 i) = coord.coord (freq 7).val i := by
  rw [coord_apply,coord_apply]
  change (basisVec 3+basisVec 1) (Equiv.swap 1 7 i) = (basisVec 3+basisVec 7) i
  simp only [PiLp.add_apply,basis_at]
  have hm : ∀ i : Ax, (Equiv.swap 1 7 i = 3 ↔ i = 3) ∧
    (Equiv.swap 1 7 i = 1 ↔ i = 7) := by decide
  simp only [(hm i).1,(hm i).2]

theorem same_weight :
    dualWeight coord Z (freq 1).val = dualWeight coord Z (freq 7).val := by
  unfold dualWeight gauss
  rw [← Equiv.prod_comp (Equiv.swap (1:Ax) 7)]
  simp_rw [permutes_Z,permutes_coord]

theorem at_origin (i : Ax) : averagedTerm (0,freq i) =
    dualWeight coord Z (freq i).val * (walsh i).avg := by
  change (fourierPhase (rep 0) (freq i).val *
    dualWeight coord Z ((freq i).val - (rep 0+rep 0))) * (walsh i).avg = _
  simp [fourierPhase,rep_zero,q]

theorem opposite : averagedTerm (0,freq 1) = -averagedTerm (0,freq 7) := by
  rw [at_origin,at_origin,opposite_walsh,same_weight,mul_neg]

theorem nonzero : averagedTerm (0,freq 1) ≠ 0 := by
  rw [at_origin]
  refine mul_ne_zero ?_ ?_
  · unfold dualWeight gauss
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  apply norm_pos_iff.mp
  have hh := (lifts.allowed_iff grid_even (freq 1).property).mpr freq_allowed
  rw [walsh,QuadraticPhase.norm_avg _ hh (ratio _)]
  norm_num

theorem averaged_norm (u : X × Frequencies grid) :
    ‖averagedTerm u‖ = reps.selected (dualWeight coord Z) u * (1/2) := by
  rw [averagedTerm,norm_mul]
  unfold selected
  by_cases h : Representatives.allowed lifts u.2.val
  · rw [if_pos h,(lifts.asPhase grid_even u.2.property).norm_avg
      ((lifts.allowed_iff grid_even u.2.property).mpr h) (ratio u.2)]
    simp [summand,term,fourierPhase]
  rw [if_neg h,QuadraticPhase.avg_zero _
    (mt (lifts.allowed_iff grid_even u.2.property).mp h),norm_zero,mul_zero,zero_mul]

theorem strict_average {m : ℝ} (hm : HasSum (reps.selected (dualWeight coord Z)) m) :
    ‖2*w*Θ‖ < m * (1/2) := by
  have hh := strict_triangle first.2 _ _ nonzero opposite
  have he : HasSum (fun u => ‖averagedTerm u‖) (m * (1/2)) :=
    (hm.mul_right _).congr_fun averaged_norm
  exact hh.trans_eq he.tsum_eq

end
end Leech24.PhaseTest
