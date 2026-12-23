import Leech24.CorrectionMap

/-!
# Applying the recovered operator gives an orthogonal image of the Leech lattice
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

variable {s : Finset Space} {A B : Space →ₗ[ℝ] Space}
  {i : Ax} {u : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}

theorem positive_moment (he : momentMap s = P.toLinearMap ∘ₗ LinearMap.adjoint P.toLinearMap) :
    Positive (momentMap s) := by
  refine ⟨moment_symm _,fun x hn => ?_⟩
  have hx : LinearMap.adjoint P.toLinearMap x ≠ 0 := by
    intro hz
    apply hn
    apply ext_inner_right ℝ
    intro y
    obtain ⟨w,rfl⟩ := P.surjective y
    change ⟪x,P.toLinearMap w⟫ = _
    rw [← LinearMap.adjoint_inner_left,hz,inner_zero_left,inner_zero_left]
  rw [he,LinearMap.comp_apply,← LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)

theorem orthogonal_of_dual (h : ∀ x, A (LinearMap.adjoint A x) = x) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, A x = U x := by
  have hs : Function.Surjective A := fun x => ⟨_,h x⟩
  have hi := (LinearMap.injective_iff_surjective (f := A)).mpr hs
  have he (x) : ‖A x‖ = ‖x‖ := by
    have ht : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_left,hi (h (A x)),
        real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (A x),norm_nonneg x]
  exact ⟨⟨LinearEquiv.ofBijective _ ⟨hi,hs⟩,he⟩,fun _ => rfl⟩

set_option maxRecDepth 6000 in
theorem standardized (he : momentMap s = P.toLinearMap ∘ₗ LinearMap.adjoint P.toLinearMap) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, correction s (P x) = U x := by
  refine orthogonal_of_dual (A := correction s ∘ₗ P.toLinearMap) ?_
  intro x
  rw [LinearMap.adjoint_comp,(correction_symm _).adjoint_eq]
  have ht := corrected (positive_moment he) x
  rw [he] at ht
  exact ht

def Recovers (s : Finset Space) (L : Submodule ℤ Space) :=
  Positive (correction s) ∧ ∃ U : Space ≃ₗᵢ[ℝ] Space,
    correction s '' (L : Set Space) = U '' (Standard.Λ : Set Space)

omit [IsZLattice ℝ L] in
theorem recovers (h : Carries P L) (he : distortion P ≤ 1/10) :
    Recovers (shortSet L) L := by
  have hm := moment_identity h he
  obtain ⟨U,hu⟩ := standardized hm
  refine ⟨positive_correction (positive_moment hm),U,?_⟩
  rw [← Packing.carries_image h,Set.image_image]
  exact congrArg (fun f : Space → Space => f '' (Standard.Λ : Set Space)) (funext hu)

end
end Leech24.Stability
