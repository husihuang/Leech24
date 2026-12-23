import Leech24.ModelIndex

/-!
# The covolume of the lattice of even coordinate sum
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open MeasureTheory ZSpan

abbrev standardBasis := (EuclideanSpace.basisFun Ax ℝ).toBasis
abbrev intGrid := Submodule.span ℤ (Set.range standardBasis)

theorem intGrid_mem (x : Space) : x ∈ intGrid ↔ ∃ z, x = iv z := by
  rw [Basis.mem_span_iff_repr_mem]
  simp only [standardBasis,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr,Set.mem_range,algebraMap_int_eq]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z,PiLp.ext fun i => (hz i).symm⟩
  · rintro ⟨z,rfl⟩ i; exact ⟨z i,rfl⟩

theorem intGrid_vol : ZLattice.covolume intGrid = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain standardBasis volume),
    measureReal_congr (fundamentalDomain_ae_parallelepiped _ _)]
  change (volume (parallelepiped ⇑(EuclideanSpace.basisFun Ax ℝ))).toReal = _
  rw [OrthonormalBasis.volume_parallelepiped,ENNReal.toReal_one]

theorem grid_sub_int : grid ≤ intGrid := by
  rintro _ ⟨z,rfl,_⟩
  exact (intGrid_mem _).mpr ⟨_,rfl⟩

instance : DiscreteTopology grid := DiscreteTopology.of_subset
    (s := (intGrid : Set Space)) (t := (grid : Set Space)) (inferInstance : DiscreteTopology intGrid) grid_sub_int

instance : IsZLattice ℝ grid where
  span_top := by
    apply top_unique
    rw [← IsZLattice.span_top (K := ℝ) (L := intGrid)]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (intGrid_mem x).mp hx
    have hg := Submodule.subset_span (R := ℝ) (s := (grid : Set Space)) (double_grid z)
    have hh := (Submodule.span ℝ (grid : Set Space)).smul_mem (1/2 : ℝ) hg
    rw [← two_smul ℝ,smul_smul] at hh
    norm_num at hh
    exact hh

theorem grid_index : grid.toAddSubgroup.relIndex intGrid.toAddSubgroup = 2 := by
  let f : Bool → Space := fun b => if b then iv (unitZ 0) else 0
  have h : Nat.card Bool = 2 := by simp
  rw [← h]
  refine relIndex_of_reps grid intGrid f ?_ ?_ ?_
  · intro b
    cases b
    · exact intGrid.zero_mem
    · exact (intGrid_mem _).mpr ⟨unitZ 0,rfl⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := (intGrid_mem x).mp hx
    by_cases ht : 2 ∣ tot z
    · exact ⟨false,by simpa [f] using ht⟩
    · refine ⟨true,?_⟩
      change iv z-iv (unitZ 0) ∈ grid
      rw [← map_sub,iv_grid,map_sub,tot_unitZ]
      omega
  · intro a b h
    cases a <;> cases b <;> first | rfl | skip
    · change (0:Space) - iv (unitZ 0) ∈ grid at h
      rw [zero_sub,Submodule.neg_mem_iff,iv_grid,tot_unitZ] at h
      omega
    · change iv (unitZ 0)-0 ∈ grid at h
      rw [sub_zero,iv_grid,tot_unitZ] at h
      omega

theorem grid_vol : ZLattice.covolume grid = 2 := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex' grid intGrid grid_sub_int
  rw [grid_index,intGrid_vol,div_one,Nat.cast_ofNat] at h
  exact h

end
end Leech24.Frame
