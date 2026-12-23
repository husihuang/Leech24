import Leech24.EighthCoset

/-!
# Norm and pair identities before and after the parity correction
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



theorem coord_right (x : Space) (i : Ax) : ⟪x,basisVec i⟫ = x i := by
  simp [coords_inner,basis_at]

theorem coord_left (x : Space) (i : Ax) : ⟪basisVec i,x⟫ = x i := by
  rw [real_inner_comm,coord_right]

theorem wt_full : wt 1 = 24 := by simp [wt_card,Ax]

theorem meet_one (c : Word) : meet 1 c = wt c := by
  simp [meet,dot,wt,tot_eq]

theorem meet_one' (c : Word) : meet c 1 = wt c := by simp [meet,dot,wt,tot_eq]

theorem bits_inner (c d : Word) : ⟪iv (bits c),iv (bits d)⟫ = (meet c d:ℝ) :=
  iv_inner _ _

theorem bits_norm (c : Word) : q (iv (bits c)) = (wt c:ℝ) := by
  rw [q,← real_inner_self_eq_norm_sq,bits_inner,bits_self]

theorem affinePoint_inner (c d : Word) (t : ℝ) :
    ⟪affinePoint c t,affinePoint d t⟫ =
    3/8 - t*((wt c:ℝ)+wt d)/8 + t^2*(meet c d:ℝ) := by
  simp only [affinePoint,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,bits_inner,meet_one,meet_one',wt_full]
  push_cast
  ring

theorem affinePoint_q (c : Word) (t : ℝ) :
    q (affinePoint c t) = 3/8 + (t^2-t/4)*(wt c:ℝ) := by
  rw [q,← real_inner_self_eq_norm_sq,affinePoint_inner,bits_self]
  ring

theorem eighth_q (c : Word) : q (eighth c) = (3+(wt c:ℝ))/8 := by
  rw [eighth_formula,affinePoint_q]
  ring

theorem eighth_plus (c : Word) (i : Ax) (hi : i ∈ supp c) :
    q (eighth c+basisVec i) = (5+(wt c:ℝ))/8 := by
  rw [q_add,coord_right,basis_norm,eighth_q,eighth_formula,affinePoint]
  simp [mem_supp.mp hi]
  ring

theorem eighth_ne (c : Word) : eighth c ≠ 0 := by
  intro hh
  have ht := eighth_q c
  rw [hh,q_zero,wt_card] at ht
  have h : (0:ℝ) ≤ (((supp c).card:ℤ):ℝ) := by positivity
  linarith

theorem eighth_plus_ne (c : Word) (i : Ax) (hi : i ∈ supp c) :
    eighth c+basisVec i ≠ 0 := by
  intro hh
  have ht := eighth_plus c i hi
  rw [hh,q_zero,wt_card] at ht
  have h : (0:ℝ) ≤ (((supp c).card:ℤ):ℝ) := by positivity
  linarith

theorem affinePoint_eq (c : Word) (r : ℝ) :
    affinePoint c (1/2-r) = eighth c + r • iv (bits c) := by
  rw [eighth_formula,affinePoint,affinePoint,sub_smul]
  abel

theorem sum_axes (c : Word) : ∑ i ∈ supp c, basisVec i = iv (bits c) := by
  rw [← half_sum,half_double]

end
end Leech24.Frame
