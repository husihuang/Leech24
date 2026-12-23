import Leech24.ModelVolume

/-!
# Integral lattices of covolume one and the dual of the standard model
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Gaussian Torus Coordinates

def euclidEquiv := EuclideanSpace.equiv Ax ℝ
def realize (A : Change Ax) : Space ≃L[ℝ] Space :=
  (euclidEquiv.trans A).trans euclidEquiv.symm

theorem realize_factor (A : Change Ax) :
    |LinearMap.det (realize A).toLinearMap| = volumeFactor A := by
  exact congrArg abs (LinearMap.det_conj A.toLinearMap euclidEquiv.symm.toLinearEquiv)

def realization (A : Change Ax) :=
  ZLattice.comap ℝ intGrid (realize A).symm.toLinearMap

instance (A : Change Ax) : DiscreteTopology (realization A) := by
  unfold realization; infer_instance

instance (A : Change Ax) : IsZLattice ℝ (realization A) := by
  unfold realization; infer_instance

theorem realization_vol (A : Change Ax) :
    ZLattice.covolume (realization A) = volumeFactor A := by
  rw [realization,covolume_image,realize_factor,intGrid_vol,mul_one]

theorem realization_set {A : Change Ax} {S : Set Space}
    (h : euclidean.Enumerates A S) : (realization A : Set Space) = S := by
  ext x
  change (realize A).symm x ∈ intGrid ↔ _
  rw [intGrid_mem,h x]
  apply exists_congr; intro z
  rw [ContinuousLinearEquiv.symm_apply_eq]
  change x = euclidEquiv.symm (A (castVec z)) ↔ euclidEquiv x = _
  rw [← ContinuousLinearEquiv.eq_symm_apply]

theorem dual_realization (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A : Change Ax, (realization A : Set Space) = dualSet L ∧
      ZLattice.covolume (realization A) = (ZLattice.covolume L)⁻¹ := by
  obtain ⟨B,hB,hv⟩ := Coordinates.matrix_of_lattice (EuclideanSpace.basisFun Ax ℝ) L
  have he : euclidean.Enumerates B (L : Set Space) := by
    intro x
    rw [hB x]
    exact Iff.rfl
  obtain ⟨A,ha⟩ := paired_exists B
  exact ⟨A,realization_set (he.dual ha),by rw [realization_vol,ha.volume,hv]⟩

theorem lattice_eq_of_volume {L M : Submodule ℤ Space}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (hle : L ≤ M) (hv : ZLattice.covolume L = ZLattice.covolume M) : L = M := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex' L M hle
  rw [hv,div_self (ZLattice.covolume_pos M MeasureTheory.volume).ne'] at h
  have hh : L.toAddSubgroup.relIndex M.toAddSubgroup = 1 := by exact_mod_cast h.symm
  exact le_antisymm hle (AddSubgroup.relIndex_eq_one.mp hh)

theorem even_unimodular (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (he : EvenSq (L : Set Space)) (hv : ZLattice.covolume L = 1) :
    dualSet (L : Set Space) = (L : Set Space) := by
  obtain ⟨A,hA,ha⟩ := dual_realization L
  have hle : L ≤ realization A := by
    change (L : Set Space) ⊆ (realization A : Set Space)
    rw [hA]
    exact fun _ hx => he.self_dual_subset hx
  rw [← hA,← lattice_eq_of_volume hle (by rw [ha,hv,inv_one])]

theorem Standard.self_dual : dualSet (Standard.Λ : Set Space) = (Standard.Λ : Set Space) :=
  even_unimodular _ Standard.standard_even Standard.standard_volume

end
end Leech24.Frame
