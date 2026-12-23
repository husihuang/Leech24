import Leech24.NearDelaunayOrbits
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Relaxed covering bound. The open representatives form a fundamental domain up to null sets
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

variable {k m : Orbit L}

theorem anchor_le (h : range (shift z (sites k)) ⊆ range (shift y (sites m))) :
    key y ≤ key z := by
  obtain ⟨i,hi⟩ := (sites_anchor k).1
  obtain ⟨j,hj⟩ := h ⟨i,rfl⟩
  change y + sites m j = z + sites k i at hj
  rw [hi,add_zero] at hj
  have hh := add_le_add_left ((sites_anchor m).2 j) (key y)
  simpa only [← key_add,add_zero,hj] using hh

theorem orbit_unique (hz : z ∈ L) (hy : y ∈ L)
    (hx : x ∈ inside (shift z (sites k))) (hu : x ∈ inside (shift y (sites m))) :
    z = y ∧ k = m := by
  have hk := (sites_legal k).translate hz
  have hm := (sites_legal m).translate hy
  have h₁ := hk.overlap hm hx hu
  have h₂ := hm.overlap hk hu hx
  have he := key_injective (le_antisymm (anchor_le h₂) (anchor_le h₁))
  subst y
  refine ⟨rfl,Subtype.ext ?_⟩
  rw [← sites_range,← sites_range]
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h₁ ⟨i,rfl⟩
    exact ⟨j,add_left_cancel (show z + sites m j = z + sites k i from hj)⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h₂ ⟨i,rfl⟩
    exact ⟨j,add_left_cancel (show z + sites k j = z + sites m i from hj)⟩

theorem inside_disjoint (L : Submodule ℤ Space) :
    Pairwise (Function.onFun Disjoint (fun k : Orbit L => inside (sites k))) := by
  intro k m hne
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact hne (orbit_unique L.zero_mem L.zero_mem ((shift_in _ _ _).mpr hx)
    ((shift_in _ _ _).mpr hy)).2

def region (L : Submodule ℤ Space) := ⋃ k : Orbit L, inside (sites k)

theorem region_open (L : Submodule ℤ Space) : IsOpen (region L) :=
  isOpen_iUnion fun k => open_inside (sites_legal k).ind

open scoped Pointwise
variable [DiscreteTopology L]

theorem fundamental (hc : CoversSq (L : Set Space) 2.000001) :
    IsAddFundamentalDomain L (region L) volume := by
  refine ⟨(region_open L).measurableSet.nullMeasurableSet,?_,?_⟩
  · filter_upwards [ae_general L] with x hg
    obtain ⟨w,hw,hx⟩ := delaunay_cover hc hg
    obtain ⟨z,hz,k,hk⟩ := hw.anchor hx
    exact ⟨⟨z,hz⟩,mem_iUnion.mpr ⟨k,hk⟩⟩
  · intro a b hne
    apply Disjoint.aedisjoint
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hu
    obtain ⟨m,hm⟩ := mem_iUnion.mp hv
    change b.val + v = a.val + u at he
    have hy := (shift_in v b.val _).mpr hm
    rw [he] at hy
    exact hne (Subtype.ext (orbit_unique a.property b.property ((shift_in _ _ _).mpr hk) hy).1)

theorem volume_orbits [IsZLattice ℝ L] (hc : CoversSq (L : Set Space) 2.000001) :
    ∑ k : Orbit L, volume.real (inside (sites k)) = ZLattice.covolume L := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (fundamental hc),region,
    measureReal_iUnion_fintype (inside_disjoint L) (fun k => (open_inside (sites_legal k).ind).measurableSet)
      (fun k => (ENNReal.toReal_pos_iff.mp (inside_pos (sites_legal k).ind)).2.ne)]

end
end Leech24.Tiling.Near
