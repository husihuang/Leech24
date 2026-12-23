import Leech24.MomentTrace

/-!
# From normalized Euclidean cone formulas to the hypotheses of the local theorem
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory Vertex
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {a b α μ : ℝ} {i j : Node}

def EdgeTrace (α : ℝ) := 0.1313766 ≤ α ∧ α ≤ 0.1313767

def EdgeTrace.data (h : EdgeTrace α) : EdgeMom where
  α := α
  β := (24/25-3/2*α)/11
  norm := by ring
  lo := h.1
  hi := h.2

theorem vertex_coeff [IsProbabilityMeasure ν] (M : Moments ν (others i) a b)
    (hn : M.Normalized 1 1) (ht : M.trace = μ) :
    a = μ/24 ∧ b = ξ μ/24 := by
  have hs := M.normalization hn
  rw [card_others,Nat.cast_ofNat] at hs
  rw [M.trace_eq,card_others,Nat.cast_ofNat] at ht
  unfold ξ
  constructor <;> linarith

theorem edge_coeff [IsProbabilityMeasure ν] (h : i ≠ j)
    (M : Moments ν (rest i j) a b) (hn : M.Normalized (24/25) (1/2)) (ht : M.trace = α)
    (he : EdgeTrace α) : a = he.data.α/23 ∧ b = he.data.β/23 := by
  have hs := M.normalization hn
  rw [rest_card h,Nat.cast_ofNat] at hs
  rw [M.trace_eq,rest_card h,Nat.cast_ofNat] at ht
  simp only [EdgeTrace.data]
  constructor <;> linarith

namespace Diagram

def vertexCone (P : Diagram) (w : Node → E) (ν : Measure Ω) (μ : ℝ) (A : Nodes) :=
  ∀ i, 0 < A i ∧ ∃ (a b : ℝ) (M : Moments ν (others i) a b),
    M.Normalized 1 1 ∧ M.trace = μ ∧
    (∀ᵐ t ∂ν, 0 < q (linearSample M (P.vRay w i) t)) ∧
    A i = P.vProd i *
      ∫ t, (C * q (linearSample M (P.vRay w i) t) / M.den t)^(-12:ℝ) ∂ν

def edgeCone (P : Diagram) (w : Node → E) (ν : Measure Ω) (α : ℝ) (B : Edges) :=
  ∀ i j, i ≠ j → 0 < B i j ∧ ∃ (a b : ℝ) (M : Moments ν (rest i j) a b),
    M.Normalized (24/25) (1/2) ∧ M.trace = α ∧
    (∀ᵐ t ∂ν, 0 < q (perp (w j-w i) (linearSample M (P.eRay w i j) t))) ∧
    B i j = (P.F i j * P.eProd i j) *
      ∫ t, (q (perp (w j-w i) (linearSample M (P.eRay w i j) t)) / M.den t)^(-p) ∂ν

variable {P : Diagram} {w : Node → E} {A : Nodes} {B : Edges}
  [IsProbabilityMeasure ν]

theorem Realizes.vertex_data (hw : P.Realizes w) (ha : P.vertexCone w ν μ A) :
    P.VertexIntegral ν μ A := by
  intro i
  obtain ⟨hp,a,b,M,hn,ht,hq,he⟩ := ha i
  obtain ⟨h₁,h₂⟩ := vertex_coeff M hn ht
  let R := M.recast h₁ h₂
  refine ⟨hp,R,?_⟩
  rw [hw.vSample_eq R]
  have hh : A i = ∫ t, P.vProd i * (P.vSample w R t)^(-12:ℝ) ∂ν := by
    rw [integral_const_mul]; exact he
  refine ⟨?_,?_,hh⟩
  · filter_upwards [hq,hn] with t h ht
    exact div_pos (mul_pos (by norm_num [C] : 0 < C) h) ht.1
  · by_contra hf
    rw [integral_undef hf] at hh
    exact hp.ne' hh

theorem Realizes.edge_data (hw : P.Realizes w) (he : EdgeTrace α) (hb : P.edgeCone w ν α B) :
    P.EdgeIntegral ν he.data B := by
  intro i j h
  obtain ⟨hp,a,b,M,hn,ht,hq,hb'⟩ := hb i j h
  obtain ⟨h₁,h₂⟩ := edge_coeff h M hn ht he
  let R := M.recast h₁ h₂
  have hh : B i j = ∫ t, P.eValue i j (P.eSample w R t) ∂ν := by
    unfold eValue
    rw [integral_const_mul]; exact hb'
  refine ⟨R,P.eSample w R,?_,?_,?_,hh⟩
  · filter_upwards [hq,hn] with t h ht using div_pos h ht.1
  · filter_upwards [hn] with t ht using hw.eSample_le h R ht.1.le
  · by_contra hf
    rw [integral_undef hf] at hh
    exact hp.ne' hh

theorem Realizes.strict_angle {Ψ : Type*} [MeasurableSpace Ψ] {η : Measure Ψ}
    [IsProbabilityMeasure η] (hw : P.Realizes w) (hμ : Good μ) (he : EdgeTrace α)
    (ha : P.vertexCone w ν μ A) (hb : P.edgeCone w η α B) :
    1 + 0.00982*P.D + 0.01*P.Z < τ*Real.log (av A) + ea B :=
  P.local_H4 hμ (hw.vertex_data ha) (hw.edge_data he hb)

end Diagram

end
end Leech24.Angle
