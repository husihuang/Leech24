import Leech24.NearSharedFace

/-!
# Relaxed covering bound. Coincident edge midpoints have the same unordered endpoints
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

def midpointWeights (i j : Node) : Nodes :=
  fun k => (if k = i then (1/2:ℝ) else 0) + (if k = j then 1/2 else 0)

theorem mid_valid (i j : Node) : midpointWeights i j ∈ stdSimplex ℝ Node := by
  constructor
  · intro k
    unfold midpointWeights
    split_ifs <;> norm_num
  · simp [midpointWeights,Finset.sum_add_distrib]; norm_num

theorem mid_bary (w : Node → Space) (i j : Node) :
    bary w (midpointWeights i j) = (1/2:ℝ) • (w i+w j) := by
  simp [bary,midpointWeights,add_smul,ite_smul,Finset.sum_add_distrib,smul_add]

theorem Legal.ends {k l : Node} (hw : Legal L w) (hb : Legal L b)
    (he : w i+w j = b k+b l) : (w i = b k ∧ w j = b l) ∨ (w i = b l ∧ w j = b k) := by
  have hh := hw.common hb (mid_valid i j) (mid_valid k l)
    (by rw [mid_bary,mid_bary,he])
  have hp : 0 < midpointWeights i j i := by
    by_cases h : i = j <;> norm_num [midpointWeights,h]
  have hx := congrFun hh (w i)
  rw [mass_at hw.ind.injective] at hx
  by_cases h : w i = b k
  · exact Or.inl ⟨h,add_left_cancel (h ▸ he : b k + w j = b k + b l)⟩
  by_cases g : w i = b l
  · rw [g,add_comm (b k)] at he
    exact Or.inr ⟨g,add_left_cancel he⟩
  have hz : mass b (midpointWeights k l) (w i) = 0 := by
    apply mass_zero
    intro a ha
    have hk : a ≠ k := fun e => h (ha.symm.trans (congrArg b e))
    have hl : a ≠ l := fun e => g (ha.symm.trans (congrArg b e))
    simp [midpointWeights,hk,hl]
  exact False.elim (hp.ne' (hx.trans hz))

end
end Leech24.Tiling.Near
