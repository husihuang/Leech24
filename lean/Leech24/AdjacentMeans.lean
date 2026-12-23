import Leech24.CycleTurns

/-!
# The normalized filters on the seven-cycle and the nine-cycle
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

variable {v : Turn n} {u : Fin n → ℤ}

def nbr (f : Fin n → ℝ) (k i : Fin n) := f (i-k) + f (i+k)

def blend (f : Fin n → ℝ) (i : Fin n) :=
  if n = 9 then (5*f i + 3*nbr f 1 i + nbr f 2 i)/13 else (2*f i + nbr f 1 i)/4

def blendZ (u : Fin n → ℤ) (i : Fin n) :=
  if n = 9 then 4*(5*u i + 3*(u (i-1) + u (i+1)) + (u (i-2) + u (i+2)))
  else 13*(2*u i + (u (i-1) + u (i+1)))

theorem blend_cast (u : Fin n → ℤ) (i : Fin n) :
    (blendZ u i : ℝ) = 52 * blend (fun i => (u i:ℝ)) i := by
  unfold blendZ blend nbr
  split <;> push_cast <;> ring

theorem blend_lower (h : ∀ i, -4.6 ≤ d i) (i : Fin n) : -4.6 ≤ blend d i := by
  unfold blend nbr
  split
  · linarith [h i,h (i-1),h (i+1),h (i-2),h (i+2)]
  linarith [h i,h (i-1),h (i+1)]

theorem blend_turn (f : Fin n → ℝ) (v : Turn n) (i : Fin n) :
    blend (f ∘ turn v) i = blend f (turn v i) := by
  simp only [blend,nbr,Function.comp_apply,turn_pair]

theorem nbr_adj (p f : Fin n → ℝ) (k : Fin n) :
    ∑ i, p i * nbr f k i = ∑ i, nbr p k i * f i := by
  have h1 : (∑ i, p i * f (i-k)) = ∑ i, p (i+k) * f i := by
    rw [← Equiv.sum_comp (Equiv.addRight k) (fun i => p i * f (i-k))]
    simp
  have h2 : (∑ i, p i * f (i+k)) = ∑ i, p (i-k) * f i := by
    rw [← Equiv.sum_comp (Equiv.subRight k) (fun i => p i * f (i+k))]
    simp
  rw [show nbr f k = (fun i => f (i-k)+f (i+k)) from rfl]
  simp only [nbr,mul_add,add_mul,sum_add_distrib,h1,h2]
  rw [add_comm]

theorem blend_adj (p d : Fin n → ℝ) :
    ∑ i, p i * blend d i = ∑ i, blend p i * d i := by
  by_cases hn : n=9
  · simp only [blend,if_pos hn,← mul_div_assoc,div_mul_eq_mul_div,← sum_div,mul_add,add_mul,
      sum_add_distrib,mul_left_comm (p _) (5:ℝ),mul_left_comm (p _) (3:ℝ),
      mul_assoc (5:ℝ),mul_assoc (3:ℝ),← mul_sum,nbr_adj p d]
  simp only [blend,if_neg hn,← mul_div_assoc,div_mul_eq_mul_div,← sum_div,mul_add,add_mul,
    sum_add_distrib,mul_left_comm (p _) (2:ℝ),mul_assoc (2:ℝ),← mul_sum,nbr_adj p d]

def mean (d : Fin n → ℝ) := (∑ i, d i) / (n:ℝ)

theorem len_pos (n : ℕ) [NeZero n] : (0:ℝ) < n := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

theorem mean_lower (h : ∀ i, -4.6 ≤ d i) : -4.6 ≤ mean d := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_comm] at hh
  exact (le_div_iff₀ (len_pos n)).mpr hh

theorem mean_total (d : Fin n → ℝ) : (n:ℝ)*mean d = ∑ i, d i := by
  rw [mean,mul_div_cancel₀ _ (len_pos n).ne']

end
end Leech24.Cycles
