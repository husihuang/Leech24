import Leech24.VertexIdentity

/-!
# A bilinear estimate including both restrictions on the diagonal
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

theorem Y_bound {i j : Node} (h : i ≠ j) :
    |P.Y i j| ≤ 0.845 * (P.x i j + 1/24) := by
  have hx := P.nonneg i j
  rw [P.Y_off h,Vertex.Y,abs_div,abs_of_pos (scale_pos hx),div_le_iff₀ (scale_pos hx)]
  unfold z K β C shift
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (P.x i j)]

theorem Y_entry (u v : Nodes) {i j : Node} (h : i ≠ j) :
    -(u i * v j * P.Y i j) ≤
    0.845 * (|u i| * |v j| * P.x i j + (u i ^ 2 + v j ^ 2)/48) := by
  apply (neg_le_abs _).trans
  rw [abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left (P.Y_bound h) (by positivity : 0 ≤ |u i| * |v j|)).trans
  nlinarith [sq_nonneg (|u i|-|v j|),sq_abs (u i),sq_abs (v j)]

theorem ea_form {X : Edges} (h : ∀ i, X i i = 0) (u v : Nodes) :
    ea (fun i j => u i*v j*X i j) = form X u v /25/24 := by
  simp only [ea,av,row_off,h,mul_zero,sub_zero,form]

theorem Y_bilinear (u v : Nodes) :
    -(0.845 * (sqSum u + sqSum v)) ≤ form P.Y u v := by
  have hmain := ea_mono (fun i j h => P.Y_entry u v h)
  let U : Nodes := fun i => |u i|
  let V : Nodes := fun i => |v i|
  have hm := mixed_bound P.symm P.bound U V
  have hu : sqSum U = sqSum u := by simp [U,sqSum]
  have hv : sqSum V = sqSum v := by simp [V,sqSum]
  rw [hu,hv] at hm
  have he : ea (fun i j => -(u i*v j*P.Y i j)) = -(form P.Y u v /25/24) := by
    simp only [ea,av,row_off,P.Y_diag,mul_zero,neg_zero,sub_zero,Finset.sum_neg_distrib,
      neg_div,form]
  rw [he,ea_mul,ea_add,ea_form P.diag U V,ea_div,ea_add,ea_left,ea_right] at hmain
  unfold av at hmain
  unfold sqSum at hm ⊢
  linarith

end Diagram

end
end Leech24.Angle
