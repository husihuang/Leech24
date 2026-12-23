import Leech24.Coordinates
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Enumeration and covolume of full lattices

In any orthonormal basis, an actual discrete, full ℤ-submodule has
an enumerating matrix whose absolute determinant equals its Haar covolume.
-/
namespace Leech24
open MeasureTheory Module Gaussian Torus
noncomputable section

variable {ι : Type} [Fintype ι]

theorem coordinates_matrix (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ A : Change ι, volumeFactor A = ZLattice.covolume L ∧
      ∀ x, x ∈ L ↔ ∃ n : ι → ℤ, x = A (castVec n) := by
  let b := IsZLattice.basis L
  let B := b.ofZLatticeBasis ℝ
  let M := B.equivFun
  let A := M.symm.toContinuousLinearEquiv
  refine ⟨A, ?_, ?_⟩
  · rw [ZLattice.covolume_eq_det_inv L b]
    change |LinearMap.det M.symm.toLinearMap| = |(↑M.det : ℝ)|⁻¹
    rw [LinearEquiv.det_coe_symm, abs_inv, LinearEquiv.coe_det]
  intro x
  have hiff : x ∈ L ↔ ∀ i, ∃ k : ℤ, (k : ℝ) = M x i := by
    have h := B.mem_span_iff_repr_mem ℤ x
    rw [show Submodule.span ℤ (Set.range B) = L from b.ofZLatticeBasis_span ℝ] at h
    simpa only [M, Basis.equivFun_apply, Set.mem_range, algebraMap_int_eq] using h
  rw [hiff]
  constructor
  · intro h
    choose n hn using h
    have he : castVec n = M x := funext hn
    exact ⟨n, by rw [he]; exact (M.symm_apply_apply _).symm⟩
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, (congrFun (M.apply_symm_apply (castVec n)) i).symm⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem Coordinates.matrix_of_lattice (b : OrthonormalBasis ι ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A : Change ι, (ofONB b).Enumerates A (L : Set V) ∧
      volumeFactor A = ZLattice.covolume L := by
  let P := (EuclideanSpace.equiv ι ℝ).symm.trans b.repr.toContinuousLinearEquiv.symm
  have hp : MeasurePreserving P := b.measurePreserving_repr_symm.comp
    (EuclideanSpace.volume_preserving_measurableEquiv ι).symm
  let L' := ZLattice.comap ℝ L P.toLinearMap
  obtain ⟨A, hv, h⟩ := coordinates_matrix L'
  refine ⟨A, ?_, hv.trans (ZLattice.covolume_comap L volume volume hp)⟩
  intro x
  change x ∈ L ↔ ∃ n, P.symm x = A (castVec n)
  rw [← h]
  change x ∈ L ↔ P (P.symm x) ∈ L
  rw [P.apply_symm_apply]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lattice_between {D N : Submodule ℤ V}
    [DiscreteTopology D] [IsZLattice ℝ D] [DiscreteTopology N]
    (H : Submodule ℤ V) (hD : D ≤ H) (hN : H ≤ N) :
    ∃ ht : DiscreteTopology H, @IsZLattice ℝ _ V _ _ H ht := by
  letI ht : DiscreteTopology H := DiscreteTopology.of_subset
    (s := (N : Set V)) (t := (H : Set V)) inferInstance hN
  exact ⟨ht, ⟨top_unique (by
    rw [← IsZLattice.span_top (K := ℝ) (L := D)]
    exact Submodule.span_mono hD)⟩⟩

end
end Leech24
