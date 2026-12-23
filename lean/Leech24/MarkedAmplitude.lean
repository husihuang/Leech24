import Leech24.MarkedLattice
import Leech24.Equation24

/-!
# The complex theta estimate for a relaxed frame
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {B : BCode} {d ℓ : ℕ}

theorem MarkedChoice.theta_upper (c : MarkedChoice e d ℓ B)
    (hb : ⇑b' = scaled e.P b r) (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) :
    thetaK e.N e.π₀.lifts (ofONB b) (spectrum a f r) ≤
      thetaForm b' (profile a f r) (recip (E L B)) := by
  obtain ⟨A,hA,_⟩ := TwoLifts.gamma_volume grid_even e.π₀.faithful e.π₀.sub e.π₀.lifts_mem
    grid_vol c.small.radical b
  have hg := good_spectrum ha f hr
  have hs := thetaK_hasSum (N := e.N) hA hg
  let K := {u : e.π₀.lifts.gamma // Dual e.N (u.val+u.val)}
  let ι : K → recip (E L B) := fun u =>
    ⟨pull e.P u.val.val,recip_iff.mpr (c.common _ u.val.property u.property)⟩
  have hi : Function.Injective ι := by
    intro u v he
    exact Subtype.ext (Subtype.ext (pull_inj e.P (congrArg (fun x : recip (E L B) => x.val) he)))
  rw [← hs.tsum_eq]
  refine Summable.tsum_le_tsum_of_inj ι hi (fun _ _ => (Real.exp_pos _).le) ?_
    hs.summable (lattice_form (recip (E L B)) b' (profile_pos ha f hr))
  intro u
  exact le_of_eq (congrArg (fun x : ℝ => Real.exp (-x)) (polar_form hb ha f hr u.val.val).symm)


theorem MarkedChoice.equation24 (c : MarkedChoice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (hb : ⇑b' = scaled e.P b r) (ha : 0 < a) (f : ℝ) :
    amplitude L a f ≤
      2*rho L * (1/2^((d+ℓ)/2)) * (a/p₀)^12 * (∏ i, fourth a f (r i)) *
        thetaForm b' (profile a f r) (recip (E L B)) := by
  have hr := hg.pos e.window
  have hh := e.π₀.bound b (by simp [Ax]) grid_even grid_vol c.small.card c.small.radical ha f hr
  have hp := rho_pos L
  have ht := hg.det_pos e.window
  have hc := p₀_pos
  have hv := Finset.prod_pos (s := Finset.univ) fun i _ => fourth_pos (hr i) a f
  rw [amplitude,channel_eq e.represents hg]
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [e.card_eq,e.index_eq,spectrum_det ha f hr,← hg.det,Real.sqrt_sq_eq_abs]
  have hz : (a/(2*p₀))^12 * (8192*rho L*|LinearMap.det e.P.toLinearMap| *
      (1/2^((d+ℓ)/2)) * ((a^12 * ∏ i, fourth a f (r i)) /
        (a^12 * |LinearMap.det e.P.toLinearMap|))) =
      2*rho L*(1/2^((d+ℓ)/2))*(a/p₀)^12*(∏ i, fourth a f (r i)) := by
    field_simp
    ring
  rw [← mul_assoc,hz]
  exact mul_le_mul_of_nonneg_left (c.theta_upper hb ha f hr) (by positivity)

end
end Leech24.Intermediate
