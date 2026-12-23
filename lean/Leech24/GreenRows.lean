import Leech24.GreenCheck
import Leech24.Sampling

/-!
# The exact row sums, norms and Laplacian of the Green matrix
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


theorem Family.col (h : Family r n) (j : Fin n) : ∑ i, green i j = 0 := by
  unfold green
  rw [← sum_div,← Int.cast_sum,show (∑ i, numerator (i-j)) = ∑ i : Fin n, numerator i from
    Equiv.sum_comp (Equiv.subRight j) numerator,h.check.1,Int.cast_zero,zero_div]

theorem Family.row (h : Family r n) (j : Fin n) : ∑ i, green j i = 0 := by
  simpa only [h.sym j] using h.col j

theorem Family.col_abs (h : Family r n) (j : Fin n) : ∑ i, |green i j| = rowBound n := by
  have ht : 0 < 12*(n:ℝ) := mul_pos (by norm_num) (len_pos n)
  simp only [green,abs_div,abs_of_pos ht,← Int.cast_abs,← sum_div,← Int.cast_sum]
  rw [show (∑ i, |numerator (i-j)|) = ∑ i : Fin n, |numerator i| from
    Equiv.sum_comp (Equiv.subRight j) (fun k => |numerator k|),h.check.2.1]
  rfl

theorem Family.row_abs (h : Family r n) (j : Fin n) : ∑ i, |green j i| = rowBound n := by
  simp only [h.sym j,h.col_abs]

theorem Family.col_sq (h : Family r n) (j : Fin n) : ∑ i, (green i j)^2 = rowSquare n := by
  simp only [green,div_pow,← Int.cast_pow,← sum_div,← Int.cast_sum]
  rw [show (∑ i, numerator (i-j)^2) = ∑ i : Fin n, numerator i ^ 2 from
    Equiv.sum_comp (Equiv.subRight j) (fun k => numerator k ^ 2),h.check.2.2.1]
  rfl

theorem Family.laplacian (h : Family r n) (j i : Fin n) :
    lap (green j) i = (if i=j then 1 else 0) - 1/(n:ℝ) := by
  have he := congrArg (fun z : ℤ => (z:ℝ)) (h.check.2.2.2.2.1 (i-j))
  have hn := (len_pos n).ne'
  simp only [lap,h.sym j]
  simp only [green,show i-1-j = i-j-1 by abel,show i+1-j = i-j+1 by abel]
  by_cases hi : i=j
  · rw [if_pos hi]
    rw [if_pos (sub_eq_zero.mpr hi)] at he
    push_cast at he
    field_simp
    linarith only [he]
  rw [if_neg hi]
  rw [if_neg (sub_ne_zero.mpr hi)] at he
  push_cast at he
  field_simp
  linarith only [he]

theorem Family.edge_sq (h : Family r n) (i j : Fin n) :
    (Cycles.edge i j:ℝ)^2 = (if j=i then 6 else 0) - Cycles.edge i j := by
  have he := h.check.2.2.2.2.2 (j-i)
  have hs : Cycles.edge i j = Cycles.edge 0 (j-i) := by
    simpa only [add_zero,show i+(j-i)=j by abel] using Symmetry.shift_edge i 0 (j-i)
  rw [hs,← Int.cast_pow,he]
  simp [sub_eq_zero]

end
end Leech24.ExteriorBounds
