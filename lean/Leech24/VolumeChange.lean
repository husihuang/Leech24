import Leech24.GridVolume

/-!
# Covolume under changes of coordinates and dilations
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open MeasureTheory ZSpan

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem discrete_of_min (L : Submodule ℤ V) {m : ℝ} (hm : 0 < m)
    (h : MinSq (L : Set V) m) : DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have he : ({0} : Set L) = {x : L | q x.val < m} := by
    ext x
    simp only [Set.mem_singleton_iff,Set.mem_setOf_eq]
    constructor
    · rintro rfl; simpa [q] using hm
    · intro hx
      by_contra hn
      exact (h x.val x.property (fun he => hn (Subtype.ext he))).not_gt hx
  rw [he]
  exact isOpen_lt (by unfold q; fun_prop) continuous_const

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem covolume_image (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : V ≃L[ℝ] V) :
    ZLattice.covolume (ZLattice.comap ℝ L e.symm.toLinearMap) =
      |LinearMap.det e.toLinearMap| * ZLattice.covolume L := by
  let b := Free.chooseBasis ℤ L
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L e.symm.toLinearEquiv) _),
    Basis.ofZLatticeBasis_comap ℝ L e.symm, ContinuousLinearEquiv.symm_symm,
    ← map_fundamentalDomain, ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZLattice.isAddFundamentalDomain b _)]
  change (volume (e.toLinearMap '' _)).toReal = _
  rw [Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

def dilate (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (r : ℝ) (hr : r ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V r hr).toContinuousLinearEquiv

theorem covolume_dilate (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 < r) :
    ZLattice.covolume (ZLattice.comap ℝ L (dilate V r hr.ne').symm.toLinearMap) =
      r ^ finrank ℝ V * ZLattice.covolume L := by
  rw [covolume_image]
  have he : (dilate V r hr.ne').toLinearMap = r • (LinearMap.id : V →ₗ[ℝ] V) := by
    ext; rfl
  rw [he,LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_pos (by positivity)]

end
end Leech24.Frame
