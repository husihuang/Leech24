import Leech24.TensorOperator
import Leech24.CorrectionMap

/-!
# Realizing every symmetric perturbation of Frobenius norm less than one
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

variable {A : Space →ₗ[ℝ] Space} {i₁ j₁ : Ax}

open Stability

set_option maxRecDepth 6000

theorem positive_gram (h : Positive A) :
    ∃ P : Space ≃L[ℝ] Space, Extraction.gram P.toLinearMap = A := by
  let b := h.1.eigenvectorBasis dim24
  let r := h.1.eigenvalues dim24
  have he (i : Ax) : A (b i) = r i • b i := h.1.apply_eigenvectorBasis dim24 i
  have hp (i : Ax) : 0 < r i := by
    have hh := h.2 _ (b.orthonormal.ne_zero i)
    rw [he,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal,if_pos rfl,mul_one] at hh
    exact hh
  let B := Symmetry.cov b (fun i => sqrt (r i))
  have hb (i : Ax) : B (b i) = sqrt (r i) • b i := by
    unfold B
    rw [Symmetry.cov_apply]
    simp [orthonormal_iff_ite.mp b.orthonormal,mul_ite,ite_smul]
  have ht : B ∘ₗ B = A := by
    apply b.toBasis.ext
    intro i
    change B (B (b i)) = A (b i)
    rw [hb,map_smul,hb,he,smul_smul,Real.mul_self_sqrt (hp i).le]
  have hi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have hh := h.2 _ hn
    rw [← ht,LinearMap.comp_apply,hx,map_zero,inner_zero_left] at hh
    exact lt_irrefl _ hh
  have hs := (LinearMap.injective_iff_surjective (f := B)).mp hi
  refine ⟨(LinearEquiv.ofBijective B ⟨hi,hs⟩).toContinuousLinearEquiv,?_⟩
  change LinearMap.adjoint B ∘ₗ B = A
  rw [show LinearMap.adjoint B = B from (Symmetry.cov_symmetric _ _).adjoint_eq,ht]

theorem realize_error (hv : Sym V) (hs : ‖V‖ < 1) :
    ∃ P : Space ≃L[ℝ] Space, err P.toLinearMap = V := by
  let A : Space →ₗ[ℝ] Space := LinearMap.id + op V
  have ha : Positive A := by
    refine ⟨fun x y => ?_,fun x hx => ?_⟩
    · simp only [A,LinearMap.add_apply,LinearMap.id_apply,inner_add_left,inner_add_right,
        hv.op_symm x y]
    simp only [A,LinearMap.add_apply,LinearMap.id_apply,inner_add_left,
      real_inner_self_eq_norm_sq,op_square]
    have hh := (abs_le.mp (abs_real_inner_le_norm V (momentVec x))).1
    rw [point_norm] at hh
    change 0 < q x + _
    linarith only [hh,mul_lt_mul_of_pos_right hs (q_pos hx)]
  obtain ⟨P,hp⟩ := positive_gram ha
  refine ⟨P,?_⟩
  ext p
  rw [err_apply,← Extraction.gram_left,hp]
  simp [A,inner_add_left,op_basis]

end
end Leech24.ExteriorBounds
