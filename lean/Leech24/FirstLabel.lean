import Leech24.OuterTensor
import Leech24.OuterLevel

/-!
# Exact dual coordinates and their sums on the entire first exterior shell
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

variable {V W : Tensor} {s t u : ℝ}

def diagGreen (n : ℕ) := ((n:ℝ)^2-1)/(12*n)

theorem Family.first_coord (h : Family r n) (hx : Level H x 1) (a : Fin r) :
    ∃ j : Fin n, (∀ i, coord H x a i = -green i j) ∧
      (∀ i, ⟪H.y a i,x⟫^2 = (1/(n:ℝ))^2 + if i=j then 1-2/(n:ℝ) else 0) := by
  obtain ⟨j,hj⟩ := hx.label a
  refine ⟨j,fun i => ?_,fun i => ?_⟩
  · simp [coord,dual,inner_sum,real_inner_smul_right,hj,mul_sub,sum_sub_distrib,
      mul_ite,← sum_mul,h.row]
  rw [real_inner_comm x,hj]
  split <;> ring

theorem Family.first_energy (h : Family r n) (hx : Level H x 1) :
    energy (coord H x) = r * rowSquare n := by
  have he (a) : ∑ i, coord H x a i ^ 2 = rowSquare n := by
    obtain ⟨j,hj,_⟩ := h.first_coord hx a
    simpa only [hj,neg_sq] using h.col_sq j
  simp only [energy,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Family.per_cycle (h : Family r n) (hx : Level H x 1) (θ : Fin r → ℝ) (a : Fin r) :
    ∑ i, beta H x θ a i * ⟪H.y a i,x⟫^2 =
      θ a*(1/(n:ℝ))^2 + (θ a/n - diagGreen n)*(1-2/n) := by
  obtain ⟨j,hj,he⟩ := h.first_coord hx a
  simp only [he,mul_add,sum_add_distrib,← sum_mul,h.beta_mass,mul_ite,mul_zero]
  simp [beta,flat,hj,green_diag,diagGreen,sub_eq_add_neg]

theorem Family.first_eval (h : Family r n) (hx : Level H x 1) (ht : Probability θ) :
    ∑ a, ∑ i, beta H x θ a i * ⟪H.y a i,x⟫^2 =
      (1/(n:ℝ))^2 + (1/(n:ℝ) - r*diagGreen n)*(1-2/n) := by
  simp only [h.per_cycle hx,sum_add_distrib,← sum_mul,ht.mass,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div,one_mul]

end
end Leech24.ExteriorBounds
