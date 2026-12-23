import Leech24.VertexLoss
import Leech24.AngleIdentity

/-!
# The two logarithmic estimates (A4a) and (A4b) from the local cone estimate
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

theorem vertex_A4a {μ : ℝ} (hμ : Good μ) {A : Nodes} (hA : ∀ i, 0 < A i)
    (ha : ∀ i, P.vertexRaw μ i ≤ Real.log (A i)) : P.vertex₁ ≤ Real.log (av A) := by
  refine le_trans ?_ (le_trans (av_mono (fun i => (P.vertex_A5 hμ i).trans (ha i))) (plain_log hA))
  unfold vertex₁ vertexLocal
  rw [av_add,av_add,av_sub,av_mul,av_const,av_div,av_mul,P.av_h]
  have hl := P.plain_loss hμ
  have he := congrArg (fun t : ℝ => t * P.D) (linear_exact μ)
  unfold ea
  linarith only [he,hl,P.H₂_le]

theorem weighted_local (μ : ℝ) :
    av (fun i => P.weight i * P.vertexLocal μ i) =
      0.48*P.D + θ*C*(1-μ+ξ μ)*(P.H₂-P.D^2) +
      ea (fun i j => P.weight i * P.E i j) +
      ξ μ*((Λ-13/25)*av (fun i => P.weight i * P.S i^2) -
        C*av (fun i => P.weight i * P.RY i)) := by
  have he i : P.weight i * P.vertexLocal μ i =
      -(C*(1-μ+ξ μ))*(P.weight i*P.h i) - ((25/2)*C*ξ μ*P.D)*P.weight i +
      (P.weight i * row P.E i) / 24 + ξ μ*((Λ-13/25)*(P.weight i * P.S i^2)
        - C*(P.weight i * P.RY i)) := by unfold vertexLocal; ring
  simp only [he,av_add,av_sub,av_mul,av_div,P.weight_h,P.av_weight,ea_row]
  linear_combination P.D * linear_exact μ

theorem vertex_A4b {μ : ℝ} (hμ : Good μ) {A : Nodes} (hA : ∀ i, 0 < A i)
    (ha : ∀ i, P.vertexRaw μ i ≤ Real.log (A i)) : P.vertex₂ ≤ Real.log (av A) := by
  have hb := av_mono fun i => mul_le_mul_of_nonneg_left
    ((P.vertex_A5 hμ i).trans (ha i)) (P.weight_pos i).le
  rw [P.weighted_local] at hb
  have hj := weighted_log P.weight_pos P.av_weight hA
  have hs := P.entropy_bound
  have hg := P.variance_gain hμ
  have hl := P.weighted_loss hμ
  change 0.48*P.D + 0.1000*P.H₂ - 0.1401*P.D^2 +
    ea (fun i j => P.weight i * P.E i j) ≤ _
  linarith only [hb,hj,hs,hg,hl]

end Diagram

end
end Leech24.Angle
