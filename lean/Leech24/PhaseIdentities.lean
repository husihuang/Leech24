import Leech24.PhaseRadical
import Leech24.PhaseBranch

/-!
# An exact check of both Poisson sums in the phase example
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Representatives Coordinates

abbrev basis := EuclideanSpace.basisFun Ax ℝ
def coord := ofONB basis
def Θ := oscillatoryTheta coord diagonal pi (7*pi/4) lattice
def summand := reps.term (dualWeight coord Z)
def averagedTerm (u : X × Frequencies grid) :=
  summand u * (lifts.asPhase grid_even u.2.property).avg

theorem volume_grid :
    ∃ A, coord.Enumerates A (grid : Set Space) ∧ volumeFactor A = 2 := by
  obtain ⟨A,hA,hv⟩ := matrix_of_lattice basis grid
  exact ⟨_,hA,hv.trans grid_vol⟩

theorem volume_gamma :
    ∃ B, coord.Enumerates B lifts.gamma ∧ volumeFactor B = 2 / (2:ℝ)^1 :=
  TwoLifts.gamma_volume grid_even faithful grid_le lift_mem grid_vol radical_size basis

theorem theta_converges :
    HasSum (fun u : lattice => kernelTerm coord diagonal pi (7*pi/4) u.val) Θ := by
  obtain ⟨_,he,_⟩ := volume_grid
  exact (oscillatory_summable transversal he Real.pi_pos (7*pi/4) diagonal_pos).hasSum

theorem first :
    HasSum summand (2*w*Θ) ∧ HasSum averagedTerm (2*w*Θ) := by
  obtain ⟨A,he,hv⟩ := volume_grid
  obtain ⟨s,hs,ht⟩ := equation21 transversal he grid_even positive (Fintype.card_fin _) hv
  have hw : w ≠ 0 := by
    intro h
    have hh := wrong_branch.1
    rw [h,Complex.zero_re] at hh
    linarith
  have hp : (pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu : 2*w*Θ = s := by
    rw [Θ,theta_eq]
    change 2*w*theta coord Z lattice = s
    rw [ht,exact_factor]
    field_simp
  rw [hu]
  exact ⟨hs,reps.averaged grid_even hs⟩

theorem second :
    ∃ (m : ℝ) (v : X → ℂ), HasSum (reps.selected (dualWeight coord Z)) m ∧
      (∀ x, HasSum (reps.after k₀.val (primalWeight coord Z) x) (v x)) ∧
      m = (Real.sqrt (∏ i, width Z i) / pi ^ 12) * ‖∑ x, v x‖ := by
  obtain ⟨B,hB,hv⟩ := volume_gamma
  obtain ⟨m,v,hm,hs,he⟩ := second_full hB positive grid_even k₀ allowed reps
    (Fintype.card_fin _) (ℓ := 1) hv
  exact ⟨m,v,hm,hs,by simpa only [pow_one,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul] using he⟩

theorem torsion :
    ‖Θ‖ ≤ 12 * (‖rootDet Z‖ / (pi ^ 12 * Real.sqrt (∏ i, diagonal i))) *
      thetaK lattice lifts coord Z := by
  obtain ⟨_,hA,hD⟩ := volume_grid
  obtain ⟨_,hB,hΓ⟩ := volume_gamma
  have hh := equation22 transversal hA hB grid_even (Fintype.card_fin 24) hD
    (d := 3) (ℓ := 1) count.2 radical_size hΓ (by decide)
    Real.pi_pos (7*pi/4) diagonal_pos
  rw [count.1] at hh
  unfold Θ Z
  convert hh using 3
  norm_num

end
end Leech24.PhaseTest
