import Leech24.RegularEdge

/-!
# The only measure-theoretic input needed by the local angle theorem
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

open MeasureTheory Real Vertex
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

def VertexIntegral (μ : ℝ) (A : Nodes) :=
  ∀ i, 0 < A i ∧ ∃ M : Moments ν (others i) (μ/24) (ξ μ/24),
    (∀ᵐ t ∂ν, 0 < M.ratio (P.vGram i) t) ∧
    Integrable (fun t => P.vProd i * M.ratio (P.vGram i) t ^ (-12:ℝ)) ν ∧
    A i = ∫ t, P.vProd i * M.ratio (P.vGram i) t ^ (-12:ℝ) ∂ν

def EdgeIntegral (e : EdgeMom) (B : Edges) :=
  ∀ i j, i ≠ j → ∃ (M : Moments ν (rest i j) (e.α/23) (e.β/23)) (z : Ω → ℝ),
    (∀ᵐ t ∂ν, 0 < z t) ∧
    (∀ᵐ t ∂ν, z t ≤ M.ratio (P.eScaled i j) t) ∧
    Integrable (fun t => P.eValue i j (z t)) ν ∧
    B i j = ∫ t, P.eValue i j (z t) ∂ν

variable {P ν} {e : EdgeMom} {μ : ℝ} {A : Nodes} {B : Edges}

theorem EdgeIntegral.nonneg (hb : P.EdgeIntegral ν e B) : 0 ≤ ea B := by
  refine ea_nonneg fun i j h => ?_
  obtain ⟨M,z,hz,_,_,he⟩ := hb i j h
  rw [he]
  exact integral_nonneg_of_ae (by
    filter_upwards [hz] with t ht using (P.eValue_pos h ht).le)

variable [IsProbabilityMeasure ν]

theorem VertexIntegral.bounds (ha : P.VertexIntegral ν μ A) (hμ : Good μ) :
    P.vertex₁ ≤ log (av A) ∧ P.vertex₂ ≤ log (av A) := by
  have hA i := (ha i).1
  have hx i : P.vertexRaw μ i ≤ log (A i) := by
    obtain ⟨h,M,hz,hi,he⟩ := ha i
    exact P.vertex_A3 M hz hi h he
  exact ⟨P.vertex_A4a hμ hA hx,P.vertex_A4b hμ hA hx⟩

theorem EdgeIntegral.lower (hb : P.EdgeIntegral ν e B) :
    ea (P.edgeLower e.k e.c e.j₀) ≤ ea B := by
  refine ea_mono fun i j h => ?_
  obtain ⟨M,z,hz,hp,hi,he⟩ := hb i j h
  rw [he]
  exact P.edge_A6 h e M hz hp hi

theorem EdgeIntegral.regular (hb : P.EdgeIntegral ν e B) (hz : P.Z = 0) : 1 < ea B := by
  apply regular_power.trans_le
  rw [← ea_const (((1+p*m)/(p+1))^(p+1) / m^p)]
  refine ea_mono fun i j h => ?_
  obtain ⟨M,z,h₁,h₂,hi,he⟩ := hb i j h
  have hf := P.F_pos i j
  have hh := tangent_integral (d := 0) hf one_pos (by norm_num [p] : 0 ≤ p)
    (Z := M.ratio (P.eScaled i j))
    (by filter_upwards [h₁,h₂] with t ht ht' using ht.trans_le ht')
    (Y := fun t => P.eValue i j (z t))
    (by filter_upwards [h₁] with t ht using P.eValue_pos h ht)
    (M.integrable _) hi (by
      filter_upwards [h₁,h₂] with t ht ht'
      rw [eValue,P.regular_prod hz h,mul_one,log_mul hf.ne' (rpow_pos_of_pos ht _).ne',
        log_rpow ht,log_one]
      have hs := log_le_log ht ht'
      unfold p
      linarith)
  rw [M.mean,← he] at hh
  rw [← P.regular_F hz h]
  have hl := mul_le_mul_of_nonneg_left (P.regular_second hz h e) hf.le
  unfold p at hh
  linarith

end Diagram

end
end Leech24.Angle
