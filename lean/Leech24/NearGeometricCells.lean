import Leech24.NearOrbitDiagram

/-!
# Assembling the actual vertex and edge sums without a boundary regularity assumption
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Lifted Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open Dirichlet Metric Filter
open scoped Topology
variable {k m : Orbit L} {a₁ a₂ : Node}

def marks [DiscreteTopology L] (_hm : MinSq (L : Set Space) 4) : Arrows L (arcs (Orbit L)) where
  vector := vector
  mass := eMass
  mem t _ := L.sub_mem ((sites_legal t.1).mem _) ((sites_legal t.1).mem _)
  chosen t h := Selection.of_edge
    (Selection.isEdge.of_sites (sites_legal t.1) (arc_off h))
    (L.sub_mem ((sites_legal t.1).mem _) ((sites_legal t.1).mem _))
  upper t _ := (sites_legal t.1).upper _ _
  nonneg _ _ := (div_pos (wedge_pos _) (kappa_pos _)).le
  around u := by
    refine le_trans (Finset.sum_le_sum ?_) (eMass_le L u)
    intro i _
    by_cases h : vector i = u <;> simp [h]


variable [DiscreteTopology L] [Nonempty (Orbit L)]

theorem vLimit (L : Submodule ℤ Space) [DiscreteTopology L] :
    4096 * (vTotal L / regularV) ≤ 25 * 1.282678 :=
  le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (vTotal_le L) regularV_pos.le) (by norm_num)) v_limit

def allCells (hm : MinSq (L : Set Space) 4) : Batch L (Orbit L) where
  P := poly hm
  A := termV
  B := termE hm
  vol := vol
  vol_pos := vol_pos
  angle k i := volume.real (wedge (VChart k i)) / vTotal L
  angle_sum := by
    simp only [← Finset.sum_div]
    exact div_self vTotal_pos.ne'
  mark := marks hm
  length k _ _ h := poly_length hm k h
  vFact := vTotal L / regularV
  eFact := kappa 23 / (24*regularE)
  vLimit := vLimit L
  eLimit := e_limit
  eNonneg := (div_pos (kappa_pos _) (mul_pos (by norm_num) regularE_pos)).le
  vertex k i := by
    unfold termV vWeight
    have hv := vol_pos k
    have ht : 0 < vTotal L := vTotal_pos
    have hr := regularV_pos
    field_simp
  edge k i j _ := by
    change vol k * termE hm k i j = kappa 23 / (24*regularE) *
      (volume.real (wedge (EChart k i j)) / kappa 23) *
      Real.sqrt (q (sites k j-sites k i)/2) * (poly hm k).F i j
    rw [mini_len,termE,eWeight,corners]
    have hv := vol_pos k
    have hk := kappa_pos 23
    have hr := regularE_pos
    field_simp

end
end Leech24.Tiling.Near
