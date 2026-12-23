import Leech24.VolumeChange

/-!
# The even unimodular realization in twenty-four dimensions
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {C : Submodule (ZMod 2) Word}

instance Golay.discrete (hC : Golay C) : DiscreteTopology hC.halfLattice :=
  discrete_of_min _ (show (0:ℝ) < 2 by norm_num) hC.model_min

instance Golay.full (hC : Golay C) : IsZLattice ℝ hC.halfLattice :=
  ⟨top_unique (by
    rw [← IsZLattice.span_top (K := ℝ) (L := grid)]
    exact Submodule.span_mono hC.exact_grid.sub)⟩

theorem Golay.half_volume (hC : Golay C) :
    ZLattice.covolume hC.halfLattice = 1/4096 := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex' grid hC.halfLattice
    hC.exact_grid.sub
  rw [grid_vol,hC.index,div_eq_iff (ZLattice.covolume_pos hC.halfLattice MeasureTheory.volume).ne'] at h
  norm_num at h
  linarith

def scale : Space ≃L[ℝ] Space := dilate Space (√2) (by positivity)

theorem Golay.lattice_comap (hC : Golay C) :
    hC.lattice = ZLattice.comap ℝ hC.halfLattice scale.symm.toLinearMap := by
  ext x
  change (∃ y, y ∈ hC.halfLattice ∧ scale y = x) ↔ scale.symm x ∈ hC.halfLattice
  constructor
  · rintro ⟨y,hy,rfl⟩; rwa [ContinuousLinearEquiv.symm_apply_apply]
  · exact fun h => ⟨_,h,scale.apply_symm_apply _⟩

instance Golay.discrete_scaled (hC : Golay C) : DiscreteTopology hC.lattice := by
  rw [hC.lattice_comap]
  infer_instance

instance Golay.full_scaled (hC : Golay C) : IsZLattice ℝ hC.lattice := by
  constructor
  rw [hC.lattice_comap]
  exact IsZLattice.span_top

theorem Golay.covolume (hC : Golay C) : ZLattice.covolume hC.lattice = 1 := by
  have h := covolume_dilate hC.halfLattice (√2) (by positivity)
  rw [hC.half_volume,show finrank ℝ Space = 24 by simp [Space,Ax],
    show (√2)^24 = (2:ℝ)^12 by
      rw [show (24:ℕ) = 2*12 by decide,pow_mul,Real.sq_sqrt (by norm_num)]] at h
  norm_num at h
  rw [hC.lattice_comap]
  exact h

namespace Standard

instance : DiscreteTopology Λ := star_golay.discrete_scaled
instance : IsZLattice ℝ Λ := star_golay.full_scaled

theorem standard_volume : ZLattice.covolume Λ = 1 := star_golay.covolume

end Standard

end
end Leech24.Frame
