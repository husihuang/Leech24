import Leech24.MarkedEdges

/-!
# Summing vertex and edge contributions over a finite orbit list
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Submodule ℤ E} {u v w : E}

variable {K : Type*} [Fintype K]

def arcs (K : Type*) [Fintype K] :=
  (Finset.univ : Finset (K × Node × Node)).filter fun t => t.2.1 ≠ t.2.2

theorem sum_arcs (f : K × Node × Node → ℝ) :
    ∑ t ∈ arcs K, f t = ∑ k, ∑ i, ∑ j ∈ others i, f (k,i,j) := by
  unfold arcs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : others i = Finset.univ.filter (fun j => i ≠ j) := by ext; simp [ne_comm]
  rw [he,Finset.sum_filter]

/-- Single representatives of the simplex orbits, with all their markings.
The two factors vFact and eFact include division by A₀ and by 24 B₀. -/
structure Cells (L : Submodule ℤ E) (K : Type*) [Fintype K] where
  P : K → Diagram
  A : K → Nodes
  B : K → Edges
  vol : K → ℝ
  vol_pos : ∀ k, 0 < vol k
  angle : K → Nodes
  angle_sum : ∑ k, ∑ i, angle k i = 1
  mark : Marks L (arcs K)
  length : ∀ k i j, i ≠ j → q (mark.vector (k,i,j)) = 4*(1+(P k).x i j)
  vFact : ℝ
  eFact : ℝ
  vLimit : 4096*vFact ≤ 25*1.282678
  eLimit : 4096*eFact ≤ 0.650353/321.1342
  eNonneg : 0 ≤ eFact
  vertex : ∀ k i, vol k * A k i = vFact * angle k i
  edge : ∀ k i j, i ≠ j → vol k * B k i j =
    eFact * mark.mass (k,i,j) * Real.sqrt (q (mark.vector (k,i,j))/2) * (P k).F i j

namespace Cells
variable (C : Cells L K)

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
      ∑ t ∈ arcs K, C.mark.mass t * edgeCost (q (C.mark.vector t)) := by
  have he k : C.vol k * ea (C.B k) =
      (C.eFact/600)*∑ i, ∑ j ∈ others i,
        C.mark.mass (k,i,j) * edgeCost (q (C.mark.vector (k,i,j))) := by
    rw [ea,av,← mul_div_assoc,← mul_div_assoc,Finset.mul_sum,Finset.sum_div,Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row,Finset.mul_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij := Ne.symm (mem_others.mp hj)
    rw [C.edge k i j hij,cost_eq_F _ _ _ (C.length k i j hij)]
    ring
  rw [weightedB,sum_arcs]
  simp only [he,← Finset.mul_sum]
  ring

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem edge_bound (hd : finrank ℝ E = 24) (hm : MinSq (L : Set E) 4)
    (hc : CoversSq (L : Set E) 2) :
    C.weightedB ≤ ∑' x : L, radialW (q x.val) := by
  have hl := C.mark.total hd hm hc
  have hs : 0 ≤ ∑' x : L, radialWeight (q x.val) := tsum_nonneg fun _ => radial_nonneg _
  rw [C.edge_sum,show (∑' x : L, radialW (q x.val)) =
      rate * ∑' x : L, radialWeight (q x.val) from ((radial_summable L).hasSum.mul_left _).tsum_eq]
  exact mul_le_mul_of_nonneg_left hl
    (div_nonneg (mul_nonneg (by norm_num) C.eNonneg) (by norm_num)) |>.trans
    (mul_le_mul_of_nonneg_right (by unfold rate; linarith [C.eLimit]) hs)

end Cells

end
end Leech24.Angle
