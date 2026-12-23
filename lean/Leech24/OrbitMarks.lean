import Leech24.WedgeTotals

/-!
# All hypotheses of the parity charge for geometric edge marks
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

theorem midpoint_match (hz : z ∈ L)
    (he : (1/2:ℝ) • direction k i j = z + (1/2:ℝ) • direction m a₁ a₂) :
    (z = 0 ∧ direction k i j = z + direction m a₁ a₂) ∨
    (z = direction k i j ∧ z + direction m a₁ a₂ = 0) := by
  let A := shift (-sites k i) (sites k)
  let B := shift (z-sites m a₁) (sites m)
  have ha : Legal L A := (sites_legal k).translate (L.neg_mem ((sites_legal k).mem i))
  have hb : Legal L B := (sites_legal m).translate (L.sub_mem hz ((sites_legal m).mem a₁))
  have h₁ : A i = 0 := neg_add_cancel _
  have h₂ : A j = direction k i j := by unfold A shift direction; abel
  have h₃ : B a₁ = z := sub_add_cancel _ _
  have h₄ : B a₂ = z + direction m a₁ a₂ := by unfold B shift direction; abel
  have hh : A i + A j = B a₁ + B a₂ := by
    rw [h₁,h₂,h₃,h₄,zero_add]
    have he' := congrArg (fun v : Space => (2:ℝ) • v) he
    simp only [smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,two_smul] at he'
    rwa [← add_assoc]
  have hm := ha.ends hb hh
  rw [h₁,h₂,h₃,h₄] at hm
  exact hm.imp (fun h => ⟨h.1.symm,h.2⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)

theorem direction_lower (hm : MinSq (L : Set Space) 4) (k : Orbit L) (h : i ≠ j) :
    4 ≤ q (direction k i j) :=
  hm.pair ((sites_legal k).mem j) ((sites_legal k).mem i) ((sites_legal k).ind.injective.ne h.symm)

def marks [DiscreteTopology L] (hm : MinSq (L : Set Space) 4) : Marks L (arcs (Orbit L)) where
  vector := vector
  mass := eMass
  mem t _ := L.sub_mem ((sites_legal t.1).mem _) ((sites_legal t.1).mem _)
  lower _ h := direction_lower hm _ (arc_off h)
  upper t _ := (sites_legal t.1).upper _ _
  nonneg _ _ := (div_pos (wedge_pos _) (kappa_pos _)).le
  around u := by
    refine le_trans (Finset.sum_le_sum ?_) (eMass_le L u)
    intro i _
    by_cases h : vector i = u <;> simp [h]
  compatible _ _ _ _ _ hz he := midpoint_match hz he

end
end Leech24.Tiling
