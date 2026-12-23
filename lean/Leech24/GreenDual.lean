import Leech24.GreenRows

/-!
# The dual vectors for a configuration of cycles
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


variable {m : Fin r → Fin n → ℕ}

def dual (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :=
  ∑ j, green i j • H.y a j

def coord (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (a : Fin r) (i : Fin n) :=
  ⟪x,dual H a i⟫

theorem Family.dual_sum (h : Family r n) (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) :
    ∑ i, dual H a i = 0 := by
  unfold dual
  rw [sum_comm]
  simp only [← sum_smul,h.col,zero_smul,sum_const_zero]

theorem Family.coord_sum (h : Family r n) (H : Hole Standard.Λ (Fin r) (Fin n))
    (x : Space) (a : Fin r) : ∑ i, coord H x a i = 0 := by
  simp only [coord,← inner_sum,h.dual_sum,inner_zero_right]

theorem Family.pair (h : Family r n) (hg : IsGram H.y) (a b : Fin r) (i j : Fin n) :
    ⟪H.y a i,dual H b j⟫ =
      if b=a then (if i=j then (1:ℝ) else 0) - 1/n else 0 := by
  simp only [dual,inner_sum,real_inner_smul_right,hg a i b,gram]
  by_cases he : b=a
  · simp only [if_pos he]
    rw [← h.laplacian,← edge_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp [he]

theorem Family.dual_inner (h : Family r n) (hg : IsGram H.y) (a b : Fin r) (i j : Fin n) :
    ⟪dual H a i,dual H b j⟫ = if b=a then green i j else 0 := by
  rw [dual,sum_inner]
  simp only [real_inner_smul_left,h.pair hg]
  by_cases he : b=a
  · simp [he,mul_sub,mul_ite,sum_sub_distrib,← sum_mul,h.row]
  simp [he]

def solve (f : Fin n → ℝ) (i : Fin n) := ∑ j, green j i * f j

theorem Family.solve_lap (h : Family r n) (f : Fin n → ℝ) (i : Fin n) :
    lap (solve f) i = f i - mean f := by
  have he : lap (solve f) i = ∑ j, lap (green j) i * f j := by
    simp only [lap,solve,mul_sum,← sum_sub_distrib,sub_mul,mul_assoc]
  rw [he]
  simp [h.laplacian,sub_mul,ite_mul,sum_sub_distrib,← mul_sum,mean]
  rw [div_eq_mul_inv,mul_comm]

theorem Family.solve_sum (h : Family r n) (f : Fin n → ℝ) : ∑ i, solve f i = 0 := by
  unfold solve
  rw [sum_comm]
  simp only [← sum_mul,h.row,zero_mul,sum_const_zero]

theorem Family.coord_expansion (h : Family r n) (hg : IsGram H.y) (x : Space) :
    ∑ a, ∑ i, coord H x a i • H.y a i = x := by
  apply sub_eq_zero.mp
  apply H.total
  intro a i
  have hc : coord H x a = solve (fun j => ⟪x,H.y a j⟫) := by
    funext j
    simp only [coord,dual,inner_sum,real_inner_smul_right,solve,h.sym j]
  rw [inner_sub_left,sub_eq_zero]
  change ⟪(synth H.y (coord H x)).1,H.y a i⟫ = _
  rw [real_inner_comm (H.y a i),hg.apply,hc,h.solve_lap,mean,← inner_sum,
    H.balanced,inner_zero_right,zero_div,sub_zero]

end
end Leech24.ExteriorBounds
