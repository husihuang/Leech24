import Leech24.EdgeQuadratic

/-!
# The exact linear term and a rational mixed-term bound
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

def edgeConst (e : EdgeMom) (i j : Node) := (e.α-e.β)*(1.5-P.x i j/2)
  + e.β*(23/2*(1-P.x i j+P.meanRay i j)) + (e.α+23*e.β/2)*P.meanRay i j

theorem edgeT_row (h : i ≠ j) (e : EdgeMom) {k : Node} (hk : k ∈ rest i j) :
    ∑ l ∈ rest i j, P.edgeT e i j k l =
      P.edgeConst e i j + (e.α+23*e.β/2)*P.ell i j k - e.β*P.h k := by
  unfold edgeT diagPlus
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hk,← Finset.mul_sum,P.eGram_row h hk,
    P.eGram_diag,edgeConst,P.ell_eq]
  ring

theorem ell_linear (h : i ≠ j) (e : EdgeMom) :
    cutForm (rest i j) (P.edgeT e i j) (P.ell i j) 1 =
      (e.α+23*e.β/2)*P.energy i j - e.β*(∑ k ∈ rest i j, P.ell i j k*P.h k) := by
  have he k (hk : k ∈ rest i j) :
      ∑ l ∈ rest i j, P.edgeT e i j k l * P.ell i j k * (1 : Nodes) l =
      P.edgeConst e i j * P.ell i j k + (e.α+23*e.β/2)*P.ell i j k^2 -
        e.β*(P.ell i j k * P.h k) := by
    simp only [Pi.one_apply,mul_one,← Finset.sum_mul,P.edgeT_row h e hk]
    ring
  rw [cutForm,Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,P.ell_sum h,mul_zero,zero_add,energy]

theorem mixed_scalar (e : EdgeMom) (x y : ℝ) :
    0.36*e.β*(x*y) ≤ 0.0313*x^2 + 0.005*y^2 := by
  have hs : e.β^2 ≤ 0.0694^2 := by nlinarith [e.beta_le,e.beta_pos]
  have hu := mul_le_mul_of_nonneg_right hs (sq_nonneg x)
  linarith only [sq_nonneg (36*e.β*x-y),hu,sq_nonneg x]

theorem ell_gain (h : i ≠ j) (e : EdgeMom) :
    (0.36*0.9289-0.0313)*P.energy i j - 0.005*P.restH i j ≤
      0.36*cutForm (rest i j) (P.edgeT e i j) (P.ell i j) 1 := by
  have he := Finset.sum_le_sum (s := rest i j) fun k _ =>
    mixed_scalar e (P.ell i j k) (P.h k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at he
  rw [P.ell_linear h e]
  have hv := mul_le_mul_of_nonneg_right e.cross_ge (P.energy_nonneg i j)
  unfold energy restH at *
  linarith

theorem base_T (h : i ≠ j) (e : EdgeMom) :
    cutForm (rest i j) (P.edgeT e i j) 1 1 = 23*P.midRatio e.k e.c e.j₀ i j := by
  rw [edgeT,← second_scaled,← P.midpoint_exact h e]
  rw [show scaleGram (P.eGram i j) 1 = P.eGram i j by
    funext k l; simp [scaleGram]]

end Diagram

end
end Leech24.Angle
