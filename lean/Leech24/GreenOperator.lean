import Leech24.GreenDual

/-!
# A bound on the dual coordinates of every vector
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

def energy (p : Fin r → Fin n → ℝ) := ∑ a, ∑ i, p a i ^ 2

def dualSum (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ) :=
  ∑ a, ∑ i, p a i • dual H a i

theorem row_pair (x y c : ℝ) :
    x*y*c ≤ |c|/2*x^2 + |c|/2*y^2 := by
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (x-y))]
  rw [abs_of_nonpos h]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x+y))]

theorem Family.row_test (h : Family r n) (f : Fin n → ℝ) :
    ∑ i, ∑ j, f i*f j*green i j ≤ rowBound n * ∑ i, f i ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, (|green i j|/2*(f i)^2 + |green i j|/2*(f j)^2) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => row_pair _ _ _
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => |green i j|/2*(f j)^2)]
      simp only [← sum_mul,← sum_div,h.col_abs,h.row_abs,← mul_sum]
      ring

theorem Family.dual_bound (h : Family r n) (hg : IsGram H.y) (p : Fin r → Fin n → ℝ) :
    q (dualSum H p) ≤ rowBound n * energy p := by
  rw [q,← real_inner_self_eq_norm_sq,dualSum,sum_inner,energy,mul_sum]
  apply sum_le_sum
  intro a _
  rw [inner_sum,sum_eq_single a]
  · refine le_trans (le_of_eq ?_) (h.row_test (p a))
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    rw [inner_sum]
    exact sum_congr rfl fun j _ => by
      rw [real_inner_smul_left,real_inner_smul_right,h.dual_inner hg,if_pos rfl,mul_assoc]
  · intro b _ he
    simp [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h.dual_inner hg,he]
  simp

theorem Family.coord_bound (h : Family r n) (hg : IsGram H.y) (x : Space) :
    energy (coord H x) ≤ rowBound n * q x := by
  have he : ⟪x,dualSum H (coord H x)⟫ = energy (coord H x) := by
    simp only [dualSum,inner_sum,real_inner_smul_right,energy,coord,sq]
  have hh := (inner_sq_le x (dualSum H (coord H x))).trans
    (mul_le_mul_of_nonneg_left (h.dual_bound hg _) (q_nonneg _))
  rw [he,sq] at hh
  rcases lt_or_ge 0 (energy (coord H x)) with hl|hl
  · apply le_of_mul_le_mul_right _ hl
    linarith only [hh]
  have hb : 0 ≤ rowBound n := by rw [← h.col_abs 0]; exact sum_nonneg (fun _ _ => abs_nonneg _)
  exact hl.trans (mul_nonneg hb (q_nonneg _))

end
end Leech24.ExteriorBounds
