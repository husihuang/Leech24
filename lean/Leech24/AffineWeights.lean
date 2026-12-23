import Leech24.LiftedMoment
import Leech24.GreenOperator

/-!
# Affine coordinates with prescribed total weights on each component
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

structure Probability (θ : Fin r → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ θ a
  mass : ∑ a, θ a = 1

def sqMass (θ : Fin r → ℝ) := ∑ a, θ a^2

omit [NeZero r] in
theorem Probability.upper (ht : Probability θ) : sqMass θ ≤ 1 := by
  rw [sqMass,← ht.mass]
  apply sum_le_sum
  intro a _
  have hh : θ a ≤ 1 := le_trans (single_le_sum (fun b _ => ht.nonneg b) (mem_univ a)) ht.mass.le
  nlinarith [ht.nonneg a]

theorem Probability.lower (ht : Probability θ) : 1 / (r:ℝ) ≤ sqMass θ := by
  have hh := sum_nonneg (s := univ) (fun a _ => sq_nonneg (θ a - 1/(r:ℝ)))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,ht.mass,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hr := len_pos r
  unfold sqMass
  field_simp at hh ⊢
  linarith

def flat (n : ℕ) (θ : Fin r → ℝ) (a : Fin r) (_ : Fin n) := θ a / (n:ℝ)
def beta (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space)
    (θ : Fin r → ℝ) (a : Fin r) (i : Fin n) :=
  flat n θ a i + coord H x a i

theorem Family.beta_mass (h : Family r n) (H : Hole Standard.Λ (Fin r) (Fin n))
    (x : Space) (θ : Fin r → ℝ) (a : Fin r) : ∑ i, beta H x θ a i = θ a := by
  simp only [beta,flat,sum_add_distrib,h.coord_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,add_zero,mul_div_cancel₀ _ (len_pos n).ne']

omit [NeZero n] [NeZero r] in
theorem flat_vec (H : Hole Standard.Λ (Fin r) (Fin n)) (θ : Fin r → ℝ) :
    vec H (flat n θ) = 0 := by
  simp only [vec,flat,← smul_sum,H.balanced,smul_zero,sum_const_zero]

theorem Family.beta_vec (h : Family r n) (hg : IsGram H.y)
    (x : Space) (θ : Fin r → ℝ) : vec H (beta H x θ) = x := by
  simp only [vec,beta,add_smul,sum_add_distrib,h.coord_expansion hg]
  rw [show (∑ a, ∑ i, flat n θ a i • H.y a i) = 0 from flat_vec H θ,zero_add]

theorem Family.beta_energy (h : Family r n) (H : Hole Standard.Λ (Fin r) (Fin n))
    (x : Space) (θ : Fin r → ℝ) :
    energy (beta H x θ) = sqMass θ / n + energy (coord H x) := by
  rw [energy,sqMass,energy,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [beta,flat,add_sq,sum_add_distrib,← mul_sum,h.coord_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,add_zero]
  have hn := (len_pos n).ne'
  field_simp

end
end Leech24.ExteriorBounds
