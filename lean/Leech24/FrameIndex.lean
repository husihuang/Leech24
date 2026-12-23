import Leech24.IndexIntervals

/-!
# Covolume transfer and the actual order of the finite quotient
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {L : Submodule ℤ Space} {s ρ : ℝ}

def rho (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :=
  (ZLattice.covolume L)⁻¹

theorem frame_volume (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (P : Space ≃L[ℝ] Space) :
    ZLattice.covolume L = 4096*|LinearMap.det P.toLinearMap| * ZLattice.covolume (preimage L P) := by
  let e := P.trans Frame.scale
  have hi : L = ZLattice.comap ℝ (preimage L P) e.symm.toLinearMap := by
    ext x
    change x ∈ L ↔ e (e.symm x) ∈ L
    rw [e.apply_symm_apply]
  have hh : e.toLinearMap = Real.sqrt 2 • P.toLinearMap := by ext; rfl
  have ht : (Real.sqrt 2)^finrank ℝ Space = 4096 := by
    rw [show finrank ℝ Space = 2*12 by simp [Space,Ax],pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  letI : DiscreteTopology (preimage L P) := by unfold preimage; infer_instance
  letI : IsZLattice ℝ (preimage L P) := by unfold preimage; infer_instance
  have he := covolume_image (preimage L P) e
  rw [← hi,hh,LinearMap.det_smul,ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4096)] at he
  exact he

namespace Decomposition
variable [DiscreteTopology L] [IsZLattice ℝ L] (e : Decomposition L s)

def index := grid.toAddSubgroup.relIndex e.N.toAddSubgroup

theorem index_eq : (e.index : ℝ) = 8192 * rho L * |LinearMap.det e.P.toLinearMap| := by
  have hi := ZLattice.covolume_div_covolume_eq_relIndex' grid e.N e.exact_grid.sub
  rw [grid_vol] at hi
  have hv := frame_volume L e.P
  change ZLattice.covolume L = 4096*|LinearMap.det e.P.toLinearMap| * ZLattice.covolume e.N at hv
  have hn := (ZLattice.covolume_pos e.N MeasureTheory.volume).ne'
  have hl := (ZLattice.covolume_pos L MeasureTheory.volume).ne'
  rw [index,← hi,rho]
  field_simp
  linarith only [hv]

theorem index_range (h : DensityData L (rho L)) (hg : Switch.Gap L (8*s)) :
    6144 < e.index ∧ e.index < 10240 := by
  have ha : (6144:ℝ) < (e.index:ℝ) ∧ (e.index:ℝ) < 10240 := by
    rw [e.index_eq,e.map_eq]
    exact e.data.index_bounds h hg
  exact_mod_cast ha

end Decomposition

end
end Leech24.Extraction
