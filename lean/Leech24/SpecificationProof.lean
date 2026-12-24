import Leech24.SpecificationMetric
import Leech24.GlobalStability

/-!
# Theorem B with a single reconstruction function for all lattices
-/
namespace Leech24.Specification
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Packing
open Real (sqrt)

open Stability

theorem error_eq (P : E ≃L[ℝ] E) : error P = distortion P := by
  have hb : ⇑(EuclideanSpace.basisFun (Fin 24) ℝ) = basisVec := by
    ext i j
    rw [basis_at,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  have ht := tensor_inner (err P.toLinearMap) (err P.toLinearMap)
  rw [real_inner_self_eq_norm_sq] at ht
  unfold error
  dsimp only
  rw [hb]
  refine Eq.trans ?_ (Real.sqrt_sq (distortion_nonneg P))
  apply congrArg Real.sqrt
  rw [distortion,ht]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq,← Symmetry.basis_kronecker]
  rfl

theorem errors_eq (L : Submodule ℤ E) :
    {t | ∃ P : E ≃L[ℝ] E, P '' leech = (L : Set E) ∧ error P = t} =
    {t | ∃ P, Carries P L ∧ distortion P = t} := by
  ext t
  simp only [Set.mem_setOf_eq,Carries,error_eq]
  exact exists_congr fun P => and_congr (image_iff P.bijective L) Iff.rfl

theorem theorem_B : B := by
  refine ⟨correction,?_⟩
  intro L hL hmin
  letI : DiscreteTopology L := hL.1
  letI : IsZLattice ℝ L := ⟨hL.2⟩
  have hr : packingRadius L = 1 := by
    have hh : 2*packingRadius L = 2 := (packing_spec L).unique hmin
    linarith
  have ht := radii L
  rw [hr] at ht
  have he := Stability.theorem_B L hr
  rw [hr,div_one] at he
  refine ⟨coveringRadius L,delta L,ht,?_,he.1,he.2.1.trans ?_,?_⟩
  · rw [errors_eq]
    exact delta_spec L
  · exact exists_congr fun U => (image_iff U.bijective L).symm
  intro hc
  obtain ⟨⟨hs,hp⟩,U,hu⟩ := he.2.2 hc
  exact ⟨shortSet L,fun _ => mem_shortSet,hs,hp,U,by rw [leech_eq];exact hu⟩

end
end Leech24.Specification
