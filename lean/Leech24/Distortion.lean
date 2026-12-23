import Leech24.Optimality

/-!
# Frobenius distance of a pulled-back form from the Euclidean form
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

def distortion (P : Space ≃L[ℝ] Space) : ℝ := ‖err P.toLinearMap‖

def delta (L : Submodule ℤ Space) : ℝ :=
  sInf {s : ℝ | ∃ P, Carries P L ∧ distortion P = s}

def Minimizer (P : Space ≃L[ℝ] Space) (L : Submodule ℤ Space) :=
  Carries P L ∧ distortion P = delta L

theorem distortion_nonneg (P : Space ≃L[ℝ] Space) : 0 ≤ distortion P := norm_nonneg _

theorem distortion_sq (P : Space ≃L[ℝ] Space) :
    distortion P ^ 2 = frobSq P.toLinearMap := rfl

theorem distortion_dev (P : Space ≃L[ℝ] Space) (x : Space) :
    |q (P x) - q x| ≤ distortion P * q x := by
  have hx : ‖momentVec x‖ = q x := by
    have hh := tensor_sq x x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    unfold q
    nlinarith [norm_nonneg (momentVec x),sq_nonneg ‖x‖]
  have he := abs_real_inner_le_norm (err P.toLinearMap) (momentVec x)
  rw [moment_error,hx] at he
  exact he

theorem distortion_bounds (h : distortion P ≤ b) (x : Space) :
    (1-b)*q x ≤ q (P x) ∧ q (P x) ≤ (1+b)*q x := by
  have he := abs_le.mp ((distortion_dev P x).trans (mul_le_mul_of_nonneg_right h (q_nonneg _)))
  constructor <;> linarith only [he.1,he.2]

theorem distortion_zero (P : Space ≃L[ℝ] Space) :
    distortion P = 0 ↔ ∀ x, q (P x) = q x := by
  constructor
  · intro hh x
    have he := distortion_dev P x
    rw [hh,zero_mul,abs_nonpos_iff,sub_eq_zero] at he
    exact he
  intro hh
  rw [distortion,norm_eq_zero]
  have hi (x y) : ⟪P x,P y⟫ = ⟪x,y⟫ := by
    have he := hh (x+y)
    rw [map_add,q_add,q_add,hh,hh] at he
    linarith only [he]
  ext p
  change ⟪P (basisVec p.1),P (basisVec p.2)⟫ - _ = (0:ℝ)
  rw [hi,sub_self]

end
end Leech24.Stability
