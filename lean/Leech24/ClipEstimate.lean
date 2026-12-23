import Leech24.Equation24

/-!
# Reduction of the eigenvalues and Poisson summation back to E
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

theorem relabel (h : (d+ℓ)%2 = 0) : (2:ℝ)^(d+ℓ) = (2^((d+ℓ)/2))^2 := by
  rw [← pow_mul,show (d+ℓ)/2 * 2 = d+ℓ by omega]

theorem Choice.clip (c : Choice e d ℓ B) (hg : Diagonalizes e.P.toLinearMap b r)
    (ha : 0 < a) (f : ℝ) (hτ : 0 < τ) (hz : ∀ i, 0 < z i)
    (hle : ∀ i, z i ≤ profile a f r i) (hu : ∀ i, τ ≤ pi^2/z i) :
    amplitude L a f ≤
      2*2^((d+ℓ)/2) * (pi*a/p₀)^12 * ((∏ i, fourth a f (r i)) / sqrt (∏ i, z i)) *
        thetaReal (E L B) τ := by
  have hr := hg.pos e.window
  obtain ⟨b',hb'⟩ := polar_basis hg hr
  have hp := rho_pos L
  have hc := p₀_pos
  have hv := Finset.prod_pos (s := Finset.univ) fun i _ => fourth_pos (hr i) a f
  have hz' := Finset.prod_pos (s := Finset.univ) fun i _ => hz i
  have hπ := Real.pi_pos
  have hL := ZLattice.covolume_pos L MeasureTheory.volume
  apply (c.equation24 hg hb' ha f).trans
  apply le_trans (mul_le_mul_of_nonneg_left (theta_mono (recip (E L B)) b' hz hle)
    (by positivity))
  have ht := theta_mono (E L B) b' (r := fun _ => τ) (z := fun i => pi^2/z i)
    (fun _ => hτ) hu
  rw [theta_const] at ht
  rw [real_transform _ _ hz,c.volume,relabel c.small.even]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
  unfold rho
  exact le_of_eq (by field_simp)

end
end Leech24.Intermediate
