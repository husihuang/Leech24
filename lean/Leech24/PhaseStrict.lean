import Leech24.PhaseAverage
import Leech24.PhaseCancellation

/-!
# Both losses in the two-torsion estimate are strict in Appendix I.3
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

theorem strict_steps :
    ∃ m : ℝ, HasSum (reps.selected (dualWeight coord Z)) m ∧
      ‖2*w*Θ‖ < m * (1/2) ∧
      m = Real.sqrt (∏ i, width Z i) / pi^12 * ‖secondSum k₀.val‖ ∧
      ‖secondSum k₀.val‖ < 48 * thetaK lattice lifts coord Z := by
  obtain ⟨m,v,hm,hv,he⟩ := second
  refine ⟨m,hm,strict_average hm,?_,strict_support⟩
  have hh : secondSum k₀.val = ∑ x, v x := sum_congr rfl (fun x _ => (hv x).tsum_eq)
  rw [hh]
  exact he

theorem strict_torsion :
    ‖Θ‖ < 12 * (‖rootDet Z‖ / (pi^12 * Real.sqrt (∏ i, diagonal i))) *
      thetaK lattice lifts coord Z := by
  obtain ⟨m,_,h₁,h₂,h₃⟩ := strict_steps
  have hp := Real.pi_pos
  have hz := positive.root_pos
  have hq := Real.sqrt_pos.mpr (Finset.prod_pos (s := univ) (fun i _ => diagonal_pos i))
  have hb : Real.sqrt (∏ i, width Z i) = ‖rootDet Z‖ ^ 2 /
      (pi ^ 12 * Real.sqrt (∏ i, diagonal i)) :=
    det_formula (Fintype.card_fin 24) hp (7*pi/4) diagonal_pos
  have hw : ‖rootDet Z‖ = pi ^ 12 * ‖w‖ := by
    rw [exact_factor,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have hw' : 0 < ‖w‖ := by
    rw [hw] at hz
    exact pos_of_mul_pos_right hz (by positivity)
  rw [norm_mul,norm_mul,Complex.norm_ofNat,h₂,hb] at h₁
  have he := h₁.trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₃
    (by positivity)) (by norm_num))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*‖w‖ by positivity)
  apply he.trans_eq
  rw [hw]
  field_simp
  ring

end
end Leech24.PhaseTest
