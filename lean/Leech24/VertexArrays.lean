import Leech24.VertexPhi

/-!
# Rescaling and the two symmetric arrays in (A3)

The diagonal entries are fixed to zero, including the diagonal of Y.
The row and column manipulations therefore also hold in full sums.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Vertex
variable {x : ℝ}

theorem scale_pos (h : 0 ≤ x) : 0 < 1+z x := by linarith [z_pos h]

theorem Y_def (h : 0 ≤ x) : Y x = K*β x - K*β x*Y x := by
  have hh := Y_identity h
  change (1+K*β x)*Y x = K*β x at hh
  linarith

theorem Y_le (h : 0 ≤ x) : Y x ≤ K*β x := by
  have hp := scale_pos h
  rw [Y,div_le_iff₀ hp]
  change z x ≤ z x * (1 + z x)
  nlinarith [sq_nonneg (z x)]

def first (μ x : ℝ) :=
  -Real.log (1+z x) + (1-(1-μ)*Λ)*Y x + μ*(Λ-1)*Y x^2

theorem first_eq (μ : ℝ) (hx : 0 ≤ x) : first μ x =
    Φ μ x - (1-μ)*β x - ξ μ*(β x*Y x) + (ξ μ*(Λ-1/25))*Y x^2 := by
  have he := Y_def hx
  unfold first Φ c₁ c₂ z
  unfold K Λ at *
  linear_combination (1-(1-μ)*(20/17))*he

theorem ξ_pos {μ : ℝ} (h : Good μ) : 0 < ξ μ := by
  unfold ξ
  linarith [h.2]

end Vertex

theorem sum_others (f : Nodes) (i : Node) :
    ∑ k ∈ others i, f k = (∑ k, f k) - f i :=
  eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))

theorem sum_others_zero {f : Nodes} {i : Node} (h : f i = 0) :
    ∑ k ∈ others i, f k = ∑ k, f k := by rw [sum_others,h,sub_zero]

def off (f : Edges) (i j : Node) := if i = j then (0:ℝ) else f i j

theorem off_row (f : Edges) (i : Node) : ∑ j, off f i j = row f i := by
  rw [row_full]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [off]
  · simp only [off,if_neg h,if_neg (Ne.symm h)]

namespace Diagram
open Vertex
variable (P : Diagram)

def B := off (fun i j => β (P.x i j))
def Y := off (fun i j => Vertex.Y (P.x i j))
def S (i : Node) := ∑ j, P.Y i j
def RY (i : Node) := ∑ j, P.Y i j * P.h j
def BY (i : Node) := ∑ j, P.B i j * P.Y i j

@[simp] theorem B_diag (i : Node) : P.B i i = 0 := if_pos rfl
@[simp] theorem Y_diag (i : Node) : P.Y i i = 0 := if_pos rfl

theorem B_off {i j : Node} (h : i ≠ j) : P.B i j = β (P.x i j) := if_neg h
theorem Y_off {i j : Node} (h : i ≠ j) : P.Y i j = Vertex.Y (P.x i j) := if_neg h

theorem B_symm (i j : Node) : P.B i j = P.B j i := by
  by_cases h : i = j
  · subst j; rfl
  · rw [P.B_off h,P.B_off (Ne.symm h),P.symm]

theorem Y_symm (i j : Node) : P.Y i j = P.Y j i := by
  by_cases h : i = j
  · subst j; rfl
  · rw [P.Y_off h,P.Y_off (Ne.symm h),P.symm]

theorem sum_B (i : Node) : ∑ j, P.B i j = C * P.h i := by
  rw [B,off_row,← P.row_δ i]
  exact (Finset.mul_sum _ _ _).symm

theorem S_upper (i : Node) : P.S i ≤ K*C*P.h i := by
  rw [mul_assoc,← P.sum_B,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j; simp
  · rw [P.Y_off h,P.B_off h]
    exact Vertex.Y_le (P.nonneg i j)

theorem first_sum (μ : ℝ) (i : Node) :
    ∑ j ∈ others i, first μ (P.x i j) =
    (∑ j ∈ others i, Φ μ (P.x i j)) - (1-μ)*(C*P.h i) - ξ μ*P.BY i +
      (ξ μ*(Λ-1/25))*sqSum (P.Y i) := by
  have he j (hj : j ∈ others i) : first μ (P.x i j) =
      Φ μ (P.x i j) - (1-μ)*P.B i j - ξ μ*(P.B i j*P.Y i j) +
      (ξ μ*(Λ-1/25))*P.Y i j^2 := by
    have h := Ne.symm (mem_others.mp hj)
    rw [P.B_off h,P.Y_off h,Vertex.first_eq μ (P.nonneg i j)]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_others,P.B_diag,P.Y_diag,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sub_zero,P.sum_B,BY,sqSum]

end Diagram

end
end Leech24.Angle
