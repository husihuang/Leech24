import Leech24.VertexMixed

/-!
# Exact vertex expansion (H1) and the local estimate (A5)
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

def vertexRaw (μ : ℝ) (i : Node) :=
  (∑ j ∈ others i, first μ (P.x i j)) +
  ξ μ / 2 * ((2*Λ-1)*(P.S i^2 - sqSum (P.Y i)) + P.crossB i)

def vertexLocal (μ : ℝ) (i : Node) :=
  -(C*(1-μ+ξ μ))*P.h i - (25/2)*C*ξ μ*P.D + row P.E i / 24 +
    ξ μ*((Λ-13/25)*P.S i^2 - C*P.RY i)

theorem identity_H1 (μ : ℝ) (i : Node) :
    P.vertexRaw μ i =
      -(C*(1-μ+ξ μ))*P.h i - (25/2)*C*ξ μ*P.D + (∑ j ∈ others i, Φ μ (P.x i j))
      + ξ μ*((Λ-13/25)*P.S i^2 - C*P.RY i)
      + (ξ μ*C/2)*(sqSum (P.Y i)+form P.x (P.Y i) (P.Y i)) := by
  rw [vertexRaw,P.first_sum,P.crossB_eq]
  unfold C
  ring

theorem vertex_A5 {μ : ℝ} (hμ : Good μ) (i : Node) :
    P.vertexLocal μ i ≤ P.vertexRaw μ i := by
  have hp : row P.E i / 24 ≤ ∑ j ∈ others i, Φ μ (P.x i j) := by
    rw [row,Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 24),mul_comm]
    exact phi_lower hμ (P.nonneg i j)
  have hq : 0 ≤ (ξ μ*C/2)*(sqSum (P.Y i)+form P.x (P.Y i) (P.Y i)) := by
    apply mul_nonneg
    · have := ξ_pos hμ
      unfold C
      positivity
    · linarith [(abs_le.mp (P.bound (P.Y i))).1]
  rw [vertexLocal,P.identity_H1]
  exact (add_le_add_right (add_le_add_left hp _) _).trans (le_add_of_nonneg_right hq)

def centered (i : Node) := P.h i + P.D
def weight (i : Node) := 1-θ*P.centered i

theorem av_RY : av P.RY = av (fun i => P.S i * P.h i) := by
  unfold RY av S
  rw [Finset.sum_comm]
  refine congrArg (· / 25) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [P.Y_symm]

theorem identity_H2 :
    av (fun i => P.weight i * (P.RY i - P.S i*P.h i)) =
    θ/50 * ∑ i, ∑ j, P.Y i j * (P.h i - P.h j)^2 := by
  let T : Edges := fun i j => P.weight i * (P.Y i j * P.h j - P.Y i j * P.h i)
  have hi i : P.weight i * (P.RY i - P.S i*P.h i) = ∑ j, T i j := by
    simp only [T,RY,S,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  have hpair i j : T i j + T j i = θ * (P.Y i j * (P.h i - P.h j)^2) := by
    unfold T weight centered
    rw [P.Y_symm j i]
    ring
  have hv := congrArg (fun F : Edges => ∑ i, ∑ j, F i j) (funext fun i => funext (hpair i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hv
  rw [Finset.sum_comm (f := fun i j => T j i)] at hv
  simp only [av,hi]
  linarith

end Diagram

end
end Leech24.Angle
