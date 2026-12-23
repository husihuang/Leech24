import Leech24.RealSeries

/-!
# The orthonormal image basis and the transported diagonal form
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

variable {P : Space ≃L[ℝ] Space}

def F (a f x : ℝ) := x^2 + ((f*x-2*pi)/a)^2
def profile (a f : ℝ) (r : Ax → ℝ) (i : Ax) := 2*a*F a f (r i)

theorem F_pos {x : ℝ} (hx : 0 < x) (a f : ℝ) : 0 < F a f x := by unfold F; positivity

theorem profile_pos (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) (i : Ax) :
    0 < profile a f r i := mul_pos (by positivity) (F_pos (hr i) _ _)

theorem width_scaled (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) (i : Ax) :
    width (spectrum a f r) i = profile a f r i / (2*r i) := by
  rw [width_formula ha f hr]
  unfold profile F
  have hi := hr i
  field_simp

def scaled (P : Space ≃L[ℝ] Space) (b : OrthonormalBasis Ax ℝ Space) (r : Ax → ℝ) (i : Ax) :=
  (sqrt (2*r i))⁻¹ • T P (b i)

theorem scaled_orthogonal (h : Diagonalizes P.toLinearMap b r) (hr : ∀ i, 0 < r i) :
    Orthonormal ℝ (scaled P b r) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold scaled
  change ⟪(sqrt (2*r i))⁻¹ • (sqrt 2 • P.toLinearMap (b i)),
    (sqrt (2*r j))⁻¹ • (sqrt 2 • P.toLinearMap (b j))⟫ = _
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    ← gram_left,h i,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]
  split
  · next he =>
      subst j
      have ht := hr i
      field_simp
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_comm]
  simp

theorem polar_basis (h : Diagonalizes P.toLinearMap b r) (hr : ∀ i, 0 < r i) :
    ∃ b' : OrthonormalBasis Ax ℝ Space, ⇑b' = scaled P b r := by
  have ho := scaled_orthogonal h hr
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space,Ax])
  exact ⟨OrthonormalBasis.mk ho hs.ge,OrthonormalBasis.coe_mk ho hs.ge⟩

theorem polar_form (hb : ⇑b' = scaled P b r) (ha : 0 < a) (f : ℝ)
    (hr : ∀ i, 0 < r i) (u : Space) :
    diagQ (ofONB b') (profile a f r) (pull P u) =
      diagQ (ofONB b) (width (spectrum a f r)) u := by
  apply Finset.sum_congr rfl
  intro i _
  change profile a f r i * (b'.repr (pull P u) i)^2 =
    width (spectrum a f r) i * (b.repr u i)^2
  rw [b'.repr_apply_apply,b.repr_apply_apply,hb,scaled,real_inner_smul_left,
    real_inner_comm (pull P u),pull_pair,real_inner_comm (b i) u,width_scaled ha f hr,
    mul_pow,inv_pow,Real.sq_sqrt (mul_nonneg zero_le_two (hr i).le)]
  ring

end
end Leech24.Intermediate
