import Leech24.ConeInteriors
import Leech24.NearOrbitScale

/-!
# Relaxed covering bound. Disjointness of vertex wedges and of transverse wedges above a fixed oriented edge
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open Dirichlet Metric Filter
open scoped Topology
variable {k m : Orbit L} {a₁ a₂ : Node}

theorem corner_in (hx : mini w i + x ∈ inside (mini w)) :
    unitFactor⁻¹ • x ∈ inside (shift (-w i) w) := by
  rw [mini_inside] at hx
  obtain ⟨a,ha,he⟩ := hx
  change unitFactor • a = unitFactor • w i + x at he
  have hh : unitFactor⁻¹ • x = -w i + a := by
    have he' : x = unitFactor • a - unitFactor • w i := by rw [he]; abel
    rw [he',smul_sub,inv_smul_smul₀ unit_pos.ne',inv_smul_smul₀ unit_pos.ne',sub_eq_neg_add]
  rw [hh]
  exact (shift_in _ _ _).mpr ha

def corners (k : Orbit L) := mini (sites k)

theorem corners_ind (k : Orbit L) : AffineIndependent ℝ (corners k) :=
  mini_ind (sites_legal k).ind

theorem corner_unique (hx : corners k i + x ∈ inside (corners k))
    (hy : corners m j + x ∈ inside (corners m)) : k = m ∧ i = j := by
  obtain ⟨h₁,h₂⟩ := orbit_unique (L.neg_mem ((sites_legal k).mem i))
    (L.neg_mem ((sites_legal m).mem j)) (corner_in hx) (corner_in hy)
  subst m
  exact ⟨rfl,(sites_legal k).ind.injective (neg_injective h₁)⟩

def VChart (k : Orbit L) (i : Node) := vMap (corners_ind k) (vIndex i)
def EChart (k : Orbit L) := edgeMap (corners_ind k)
def direction (k : Orbit L) (i j : Node) := sites k j - sites k i

theorem v_unique (hx : x ∈ wedge (VChart k i)) (hy : x ∈ wedge (VChart m j)) :
    k = m ∧ i = j := by
  obtain ⟨t,ht,hu⟩ := ((near_vertex (vMap_at (corners_ind k) (vIndex i)) hx).and
    (near_vertex (vMap_at (corners_ind m) (vIndex j)) hy)).exists
  exact corner_unique ht hu

theorem e_unique {u : Cross} (h : i ≠ j) (h' : a₁ ≠ a₂)
    (he : direction k i j = direction m a₁ a₂)
    (hx : u ∈ wedge (EChart k i j)) (hy : u ∈ wedge (EChart m a₁ a₂)) :
    k = m ∧ i = a₁ ∧ j = a₂ := by
  have hd : corners k j-corners k i = corners m a₂-corners m a₁ := by
    rw [corners,corners,mini_sub,mini_sub,show sites k j-sites k i = sites m a₂-sites m a₁ from he]
  obtain ⟨z,rfl⟩ := drop_surj (corners k j-corners k i) u
  rw [hd] at hy
  have ha := near_edge (corners_ind k) h hx
  rw [hd] at ha
  obtain ⟨t,ht,hu⟩ := (ha.and (near_edge (corners_ind m) h' hy)).exists
  obtain ⟨rfl,rfl⟩ := corner_unique ht hu
  exact ⟨rfl,rfl,(corners_ind k).injective (sub_left_inj.mp hd)⟩

end
end Leech24.Tiling.Near
