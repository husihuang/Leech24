import Leech24.Frequencies

/-!
# Equation (24) for the fixed intermediate lattice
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
  {s : ℝ} {e : Decomposition L s} {B : BCode} {d ℓ : ℕ}

theorem rho_pos (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] : 0 < rho L :=
  inv_pos.mpr (ZLattice.covolume_pos L MeasureTheory.volume)

theorem Choice.equation24 (c : Choice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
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
