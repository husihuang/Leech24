import Leech24.PhaseSigns
import Leech24.PhaseEntries

/-!
# Linking both changes of sign to the actual dual sums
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

def dualSeries (t : Test) (u : X × Frequencies grid) := testDual t (point u.1) u.2
def gridSum (t : Test) (x : X) := ∑' u : grid, testPrimal t (point x) u.val
def total (t : Test) := ∑ x, gridSum t x

theorem sum_identity (t : Test) :
    HasSum (fun u => coef * dualSeries t u) (total t) :=
  sum_rows (fun x => primal_sum t (point x))

theorem unscaled_sum (t : Test) :
    HasSum (dualSeries t) (total t / coef) := by
  rw [div_eq_inv_mul]
  refine ((sum_identity t).mul_left coef⁻¹).congr_fun fun u => ?_
  exact (inv_mul_cancel_left₀ coef_ne _).symm

theorem normal_sum (x : X) : gridSum 0 x = thetaCoset coord Z grid (rep x) := by
  let d : grid := ⟨iv (shift x),shift_grid x⟩
  unfold thetaCoset
  rw [← (Equiv.subRight d).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [normal_primal]
  change _ = gauss _ (coord.coord ((u.val-iv (shift x))+rep x))
  rw [point,show u.val+(rep x - iv (shift x)) = u.val-iv (shift x)+rep x by abel]

theorem normal_total : total 0 = Θ := by
  obtain ⟨_,he,_⟩ := volume_grid
  rw [Θ,theta_eq]
  change ∑ x, gridSum 0 x = theta coord Z lattice
  simp_rw [normal_sum]
  exact (transversal.theta_sum he positive).tsum_eq.symm

theorem natural_scale : coef * (2*w) = 1 := by
  have hp : (pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : w ≠ 0 := by
    intro h
    have hh := wrong_branch.1
    rw [h,Complex.zero_re] at hh
    linarith
  rw [coef,prefactor_even positive (n := 12) (Fintype.card_fin _),exact_factor]
  field_simp

theorem test_normal : HasSum (dualSeries 0) (2*w*Θ) := by
  have he : total 0 / coef = 2*w*Θ := by
    rw [normal_total,div_eq_iff coef_ne,mul_comm _ coef,← mul_assoc,natural_scale,one_mul]
  rw [← he]
  exact unscaled_sum _

end
end Leech24.PhaseTest
