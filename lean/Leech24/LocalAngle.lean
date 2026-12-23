import Leech24.AngleInput

/-!
# The strict local inequality (H4) and the simplex estimate (A7)
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

open MeasureTheory Real Vertex

theorem vertex₁_nonneg : 0 ≤ P.vertex₁ := by
  refine add_nonneg (mul_nonneg (by norm_num) P.D_nonneg) (ea_nonneg fun i j _ => ?_)
  have hx := P.nonneg i j
  unfold E edgeE
  positivity

theorem strict_nonregular (e : EdgeMom) {A B : ℝ} (hz : 0 < P.Z)
    (ha₁ : P.vertex₁ ≤ A) (ha₂ : P.vertex₂ ≤ A)
    (hb : ea (P.edgeLower e.k e.c e.j₀) ≤ B) (hb₀ : 0 ≤ B) :
    1 + 0.00982*P.D + 0.01*P.Z < τ*A+B := by
  have hτ : 0 < τ := by norm_num [τ]
  have ht := mul_nonneg (show 0 ≤ θ by norm_num [θ]) P.D_nonneg
  have hu := mul_le_mul_of_nonneg_left ha₂ hτ.le
  have hv := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ha₁ hτ.le).trans (le_add_of_nonneg_right hb₀)) ht
  have h₁ := P.combined_lower e.params e.k_le e.c_le e.j_ge
  unfold combined at h₁
  have hh : 1 + 0.00982*P.D + 0.31*P.D^2 + 0.011913*P.Z ≤ τ*A+B + θ*P.D*(τ*A+B-1) := by
    linarith only [h₁,hu,hv,hb]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+θ*P.D by linarith)
  have hdz := mul_le_mul_of_nonneg_right P.D_le hz.le
  unfold θ at hh ⊢
  linarith only [hh,hdz,hz,sq_nonneg P.D]

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {ν : Measure Ω} {η : Measure Ψ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
  {e : EdgeMom} {μ : ℝ} {A : Nodes} {B : Edges}

theorem local_H4 (hμ : Good μ) (ha : P.VertexIntegral ν μ A) (hb : P.EdgeIntegral η e B) :
    1 + 0.00982*P.D + 0.01*P.Z < τ*log (av A) + ea B := by
  obtain ⟨ha₁,ha₂⟩ := ha.bounds hμ
  rcases P.Z_nonneg.eq_or_lt with hz|hz
  · have hA := mul_nonneg (show 0 ≤ τ by norm_num [τ]) (P.vertex₁_nonneg.trans ha₁)
    rw [P.regular_D hz.symm,← hz]
    linarith only [hA,hb.regular hz.symm]
  · exact P.strict_nonregular e hz ha₁ ha₂ hb.lower hb.nonneg

theorem local_A7 (hμ : Good μ) (ha : P.VertexIntegral ν μ A) (hb : P.EdgeIntegral η e B) :
    1 ≤ ea B + τ*log (av A) := by
  linarith only [P.local_H4 hμ ha hb,P.D_nonneg,P.Z_nonneg]

end Diagram

end
end Leech24.Angle
