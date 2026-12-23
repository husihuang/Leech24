import Leech24.LiftedMarks
import Leech24.AngleCells

/-!
# Regularized and original cell averages on the same domain
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

open MeasureTheory
variable {L : Submodule ℤ Space} {x : Space} {s : ℝ}

variable {K : Type*} [Fintype K]

structure Batch (L : Submodule ℤ Space) (K : Type*) [Fintype K] where
  P : K → Diagram
  A : K → Nodes
  B : K → Edges
  vol : K → ℝ
  vol_pos : ∀ k, 0 < vol k
  angle : K → Nodes
  angle_sum : ∑ k, ∑ i, angle k i = 1
  mark : Arrows L (arcs K)
  length : ∀ k i j, i ≠ j → q (mark.vector (k,i,j)) = 4*(1+fac*(P k).x i j)
  vFact : ℝ
  eFact : ℝ
  vLimit : 4096*vFact ≤ 25*1.282678
  eLimit : 4096*eFact ≤ 0.650353/321.1342
  eNonneg : 0 ≤ eFact
  vertex : ∀ k i, vol k * A k i = vFact * angle k i
  edge : ∀ k i j, i ≠ j → vol k * B k i j =
    eFact * mark.mass (k,i,j) * Real.sqrt (q (mark.vector (k,i,j))/2) * (P k).F i j

namespace Batch
variable (C : Batch L K)

def D := 4096 * ∑ k, C.vol k
def weightedA := 4096 * ∑ k, C.vol k * av (C.A k)
def weightedB := 4096 * ∑ k, C.vol k * ea (C.B k)

theorem D_pos [Nonempty K] : 0 < C.D :=
  mul_pos (by norm_num) (Finset.sum_pos (fun i _ => C.vol_pos i) Finset.univ_nonempty)

theorem vertex_bound : C.weightedA ≤ 1.282678 := by
  have he k : C.vol k * av (C.A k) = (C.vFact/25) * ∑ i, C.angle k i := by
    simp only [av,← mul_div_assoc,Finset.mul_sum,C.vertex]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    ring
  simp only [weightedA,he,← Finset.mul_sum,C.angle_sum]
  linarith [C.vLimit]

theorem edge_sum :
    C.weightedB = (4096*C.eFact/600)*
      ∑ t ∈ arcs K, C.mark.mass t * edgeFactor (q (C.mark.vector t)) := by
  have he k : C.vol k * ea (C.B k) =
      (C.eFact/600)*∑ i, ∑ j ∈ others i,
        C.mark.mass (k,i,j) * edgeFactor (q (C.mark.vector (k,i,j))) := by
    rw [ea,av,← mul_div_assoc,← mul_div_assoc,Finset.mul_sum,Finset.sum_div,Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row,Finset.mul_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := Ne.symm (mem_others.mp hj)
    rw [C.edge k i j hij,value (C.length k i j hij) (C.mark.upper _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩))]
    ring
  rw [weightedB,sum_arcs]
  simp only [he,← Finset.mul_sum]
  ring


theorem edge_bound [DiscreteTopology L] :
    fac^12 * C.weightedB ≤ 1.001 * edgeTotal L := by
  have hs : 0 ≤ ∑' x : L, core L x.val := tsum_nonneg fun _ => core_nonneg _ _
  have hb : C.weightedB ≤ rate * ∑' x : L, core L x.val := by
    rw [C.edge_sum]
    exact mul_le_mul_of_nonneg_left C.mark.total
      (div_nonneg (mul_nonneg (by norm_num) C.eNonneg) (by norm_num)) |>.trans
      (mul_le_mul_of_nonneg_right (by unfold rate; linarith [C.eLimit]) hs)
  rw [edgeTotal_eq]
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg fac_pos.le 12)).trans_eq (by ring)

end Batch

end
end Leech24.Lifted
