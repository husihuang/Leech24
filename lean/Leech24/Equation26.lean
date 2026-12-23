import Leech24.ClipProduct

/-!
# The anisotropic estimate, equation (26)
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

theorem Choice.equation26 (c : Choice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (ha : 0 < a) (f : ℝ) (ht : 0 < τ) :
    amplitude L a f ≤
      (pi/p₀)^12 * 2^((d+ℓ)/2) / 2048 * thetaReal (E L B) τ *
        (∏ i, direction a f τ (r i)) := by
  have hr := hg.pos e.window
  have hc := p₀_pos
  have hz := clipped_pos ha f ht hr
  have he := c.clip hg ha f ht hz (fun _ => min_le_left _ _) (fun i =>
    (le_div_iff₀ (hz i)).mpr (by rw [mul_comm]; exact (le_div_iff₀ ht).mp (min_le_right _ _)))
  rw [clip_product ha f ht hr] at he
  apply he.trans
  exact le_of_eq (by field_simp; ring)

end
end Leech24.Intermediate
