import Leech24.ClipEstimate

/-!
# The isotropic estimate, equation (25)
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

def scalar (a f : ℝ) := (a^2+f^2)/(8*a)

theorem scalar_pos (ha : 0 < a) (f : ℝ) : 0 < scalar a f := by unfold scalar; positivity

theorem scalar_le (ha : 0 < a) (f : ℝ) (r : Ax → ℝ) (i : Ax) :
    pi^2/scalar a f ≤ profile a f r i := by
  have hp : 0 < a^2+f^2 := by positivity
  unfold scalar profile F
  field_simp
  linarith only [sq_nonneg ((a^2+f^2)*r i - 2*pi*f)]

theorem Choice.equation25 (c : Choice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (ha : 0 < a) (f : ℝ) :
    amplitude L a f ≤
      2*2^((d+ℓ)/2) * ((a^2+f^2)/(8*pi*p₀))^12 * (∏ i, fourth a f (r i)) *
        thetaReal (E L B) (scalar a f) := by
  have hs := scalar_pos ha f
  have hp := Real.pi_pos
  have hc := p₀_pos
  have ht := c.clip hg ha f hs (z := fun _ => pi^2/scalar a f)
    (fun _ => by positivity) (scalar_le ha f r)
    (fun _ => le_of_eq (div_div_cancel₀ (by positivity : pi^2 ≠ 0)).symm)
  apply ht.trans
  rw [Finset.prod_const,Finset.card_univ,show Fintype.card Ax = 12*2 by simp [Ax],
    pow_mul,Real.sqrt_sq (by positivity)]
  have he : (pi*a/p₀)^12 / (pi^2/scalar a f)^12 =
      ((a^2+f^2)/(8*pi*p₀))^12 := by
    rw [← div_pow]
    congr 1
    unfold scalar; field_simp
  rw [← he]
  exact le_of_eq (by ring)

end
end Leech24.Intermediate
