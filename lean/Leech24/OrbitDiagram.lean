import Leech24.OrbitMarks
import Leech24.EdgeDeterminant

/-!
# Realizing the local estimates on the Delaunay representatives
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open Dirichlet Metric Filter
open scoped Topology
variable {k m : Orbit L} {a₁ a₂ : Node}

theorem has_diagram (hm : MinSq (L : Set Space) 4) (k : Orbit L) :
    ∃ P : Diagram, P.Realizes (corners k) := by
  obtain ⟨c,d,hd,_,he,_⟩ := (sites_legal k).ball
  let y := fun i => unitFactor • (sites k i-c)
  have hy i j : y i-y j = corners k i-corners k j := by
    unfold y
    rw [← smul_sub,sub_sub_sub_cancel_right,corners,mini_sub]
  have hr (i) : q (y i) ≤ 1 := by
    unfold y
    rw [q_smul,unit_sq,q_sub_comm,he]
    linarith
  have hsep (i j) (h : i ≠ j) : 2 ≤ q (y i-y j) := by
    rw [hy,corners,mini_q]
    have hh := direction_lower hm k h.symm
    unfold direction at hh
    linarith
  exact ⟨Diagram.ofSites y hr hsep,fun i j h => (congrArg q (hy i j)).symm.trans
    (Diagram.realizes_ofSites hr hsep i j h)⟩

def poly (hm : MinSq (L : Set Space) 4) (k : Orbit L) := (has_diagram hm k).choose

theorem poly_real (hm : MinSq (L : Set Space) 4) (k : Orbit L) :
    (poly hm k).Realizes (corners k) := (has_diagram hm k).choose_spec

theorem poly_length (hm : MinSq (L : Set Space) 4) (k : Orbit L) (h : i ≠ j) :
    q (direction k i j) = 4*(1+(poly hm k).x i j) := by
  have hh := poly_real hm k i j h
  rw [corners,mini_q,q_sub_comm] at hh
  unfold direction; linarith

def vol (k : Orbit L) := volume.real (inside (corners k))
theorem vol_pos (k : Orbit L) : 0 < vol k := inside_pos (corners_ind k)

def termV (k : Orbit L) (i : Node) := vWeight (vol k) (VChart k i)
def termE (hm : MinSq (L : Set Space) 4) (k : Orbit L) :=
  eWeight (poly hm k) (corners k) (vol k) (EChart k)

theorem actual_v (hm : MinSq (L : Set Space) 4) (k : Orbit L) :
    (poly hm k).vertexCone (corners k) (refLaw (Fin 24) 12 (1/2)) cV (termV k) :=
  vertex_cones (F := VChart k) _ (vol_pos k)
    (fun i => vMap_at (corners_ind k) (vIndex i))
    (fun i => vol_chart (vMap_at (corners_ind k) (vIndex i)))

theorem actual_e (hm : MinSq (L : Set Space) 4) (k : Orbit L) :
    (poly hm k).edgeCone (corners k) (refLaw (Fin 23) (23/2) (2/3)) cE (termE hm k) := by
  apply edge_cones (G := EChart k) _ (vol_pos k) (corners_ind k).injective
  · intro i j h
    rw [EChart,edgeMap,dif_pos h]
    exact eMap_at _ _ _
  · intro i j h
    rw [EChart,edgeMap,dif_pos h,edge_volume,vol_chart (vMap_at _ _)]
    rfl

end
end Leech24.Tiling
