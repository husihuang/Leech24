import Leech24.LocalAngle
import Leech24.CornerVectors

/-!
# Euclidean cone integrals and the direction of the normal projection inequality
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory Real

def perp (d x : E) := x - (⟪x,d⟫ / q d) • d

theorem perp_le (d x : E) : q (perp d x) ≤ q x := by
  rw [perp,q_sub,q_smul,real_inner_smul_right]
  rcases (q_nonneg d).eq_or_lt with hz|hp
  · rw [← hz]; simp
  · field_simp
    nlinarith [sq_nonneg ⟪x,d⟫]

theorem perp_orthogonal {d : E} (hd : q d ≠ 0) (x : E) : ⟪perp d x,d⟫ = 0 := by
  rw [perp,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change ⟪x,d⟫ - ⟪x,d⟫ / q d * q d = 0
  rw [div_mul_cancel₀ _ hd,sub_self]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {s : Finset Node} {a b : ℝ}

def linearSample (M : Moments ν s a b) (v : Node → E) (t : Ω) :=
  ∑ k ∈ s, M.u t k • v k

theorem sample_ratio (M : Moments ν s a b) (v : Node → E) {G : Edges} (r : ℝ)
    (hg : ∀ i ∈ s, ∀ j ∈ s, G i j = r * ⟪v i,v j⟫) (t : Ω) :
    M.ratio G t = r * q (linearSample M v t) / M.den t := by
  rw [Moments.ratio,linearSample,q_sum,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hg i hi j hj]
  ring

namespace Diagram
open Vertex
variable {P : Diagram} {w : Node → E} {i j : Node} {μ : ℝ} {e : EdgeMom}

def vSample (P : Diagram) (w : Node → E)
    (M : Moments ν (others i) (μ/24) (ξ μ/24)) (t : Ω) :=
  C * q (linearSample M (P.vRay w i) t) / M.den t

def eSample (P : Diagram) (w : Node → E)
    (M : Moments ν (rest i j) (e.α/23) (e.β/23)) (t : Ω) :=
  q (perp (w j - w i) (linearSample M (P.eRay w i j) t)) / M.den t

theorem Realizes.vSample_eq (hw : P.Realizes w)
    (M : Moments ν (others i) (μ/24) (ξ μ/24)) :
    M.ratio (P.vGram i) = P.vSample w M :=
  funext fun t => sample_ratio M (P.vRay w i) C (fun _ hj _ hk => hw.vertex hj hk) t

theorem Realizes.eSample_le (hw : P.Realizes w) (h : i ≠ j)
    (M : Moments ν (rest i j) (e.α/23) (e.β/23)) {t : Ω} (ht : 0 ≤ M.den t) :
    P.eSample w M t ≤ M.ratio (P.eScaled i j) t := by
  rw [sample_ratio M (P.eRay w i j) 1 (fun _ hk _ hl => by
    rw [one_mul]; exact hw.edge h hk hl) t,one_mul]
  exact div_le_div_of_nonneg_right (perp_le _ _) ht

end Diagram

end
end Leech24.Angle
