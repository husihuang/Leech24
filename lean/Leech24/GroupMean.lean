import Leech24.AutGroup

/-!
# Uniform expectation on the finite automorphism group
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

def av : (Aut → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ g, f g) / Fintype.card Aut
  map_add' f h := by simp only [Pi.add_apply,sum_add_distrib,add_div]
  map_smul' x f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum,mul_div_assoc]

variable {α : Type*} {x : ℝ} {f h : Aut → ℝ}

theorem av_eq (f : Aut → ℝ) : av f = (∑ g, f g) / Fintype.card Aut := rfl

theorem card_pos : 0 < (Fintype.card Aut : ℝ) := by exact_mod_cast Fintype.card_pos

@[simp] theorem av_const (x : ℝ) : av (fun _ => x) = x := by
  rw [av_eq,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ card_pos.ne']

theorem av_congr (e : ∀ g, f g = h g) : av f = av h := congrArg av (funext e)

theorem av_add (f h : Aut → ℝ) :
    av (fun g => f g + h g) = av f + av h := av.map_add f h

theorem av_sub (f h : Aut → ℝ) :
    av (fun g => f g - h g) = av f - av h := av.map_sub f h

theorem av_mul (c : ℝ) (f : Aut → ℝ) : av (fun g => c * f g) = c * av f :=
  av.map_smul c f

theorem av_mul' (c : ℝ) (f : Aut → ℝ) : av (fun g => f g * c) = av f * c := by
  simp only [mul_comm _ c,av_mul]

theorem av_div (f : Aut → ℝ) (c : ℝ) : av (fun g => f g / c) = av f / c := by
  simp only [div_eq_mul_inv,av_mul']

theorem av_sum (s : Finset α) (u : Aut → α → ℝ) :
    av (fun g => ∑ i ∈ s, u g i) = ∑ i ∈ s, av fun g => u g i := by
  simp only [av_eq,← sum_div]
  rw [sum_comm]

theorem av_right (b : Aut) (f : Aut → ℝ) : av (fun g => f (g*b)) = av f :=
  congrArg (fun v : ℝ => v / Fintype.card Aut) (Equiv.sum_comp (Equiv.mulRight b) f)

theorem lt_av (hx : ∀ g, x < f g) : x < av f := by
  rw [av_eq,lt_div_iff₀ card_pos,mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_lt_sum_of_nonempty univ_nonempty (fun g _ => hx g)

end
end Leech24.Symmetry
