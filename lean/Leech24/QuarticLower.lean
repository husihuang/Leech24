import Leech24.SimplexWalks

/-!
# Rational moment bounds and a quartic test for a positive orientation
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Rigidity ExteriorBounds Stability
variable {H : Hole Standard.Λ (Fin 1) (Fin 25)} {R : ℝ}

variable {f : Aut → ℝ} {r : Ax → ℝ} {a s : ℝ}

theorem normalized_powers (he : specPow d 2 = 1) :
    |specPow d 3| ≤ 1 ∧ specPow d 4 ≤ 1 := by
  have hi (i) : d i ^ 2 ≤ 1 := by
    rw [← he]
    exact single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  constructor
  · apply (abs_sum_le_sum_abs _ _).trans
    conv_rhs => rw [← he]
    refine sum_le_sum fun i _ => ?_
    have hh : |d i| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact hi i) zero_le_one
    rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hh
  conv_rhs => rw [← he]
  refine sum_le_sum fun i _ => ?_
  rw [show (4:ℕ) = 2+2 by decide,pow_add]
  exact mul_le_of_le_one_right (sq_nonneg _) (hi i)

theorem bounds25 (h : Moments d (11/150) (-1/4500) (307/900000) f)
    (he : specPow d 2 = 1) :
    av f = 0 ∧ av (fun g => f g ^ 2) = 11/44850 ∧
    -(1/8633625) ≤ av (fun g => f g ^ 3) ∧
    901/5396015625 ≤ av (fun g => f g ^ 4) := by
  obtain ⟨h₃,h₄⟩ := normalized_powers he
  refine ⟨h.first,?_,?_,?_⟩
  · rw [h.second,kSecond,he]; norm_num
  · rw [h.third,kThird,cThree]
    linarith only [(abs_le.mp h₃).2]
  rw [h.fourth,k4_formula,he,cFour,alpha]
  linarith only [h₄]

def testValue (a b x : ℝ) := (a-x)*(x+b)*(x+a)^2

theorem test_avg (a b : ℝ) (hf : av f = 0) :
    av (fun g => testValue a b (f g)) =
      b*a^3 + (a^2-b*a)*av (fun g => f g ^ 2)
      - (b+a)*av (fun g => f g ^ 3) - av (fun g => f g ^ 4) := by
  have he (x : ℝ) : testValue a b x = b*a^3 + (a^3+b*a^2)*x +
      (a^2-b*a)*x^2 - (b+a)*x^3 - x^4 := by unfold testValue; ring
  simp only [he,av_sub,av_add,av_mul,av_const,hf,mul_zero,add_zero]

theorem succeeds25 (h : Moments d (11/150) (-1/4500) (307/900000) f)
    (he : specPow d 2 = 1) (hb : ∀ g, -0.271 ≤ f g) : ∃ g, 0.0161 < f g := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds25 h he
  have hn : av (fun g => testValue 0.0161 0.271 (f g)) < -9/10^9 := by
    rw [test_avg _ _ h₁,h₂]
    linarith only [h₃,h₄]
  by_contra! ha
  have hp : 0 ≤ av (fun g => testValue 0.0161 0.271 (f g)) := by
    rw [av_eq]
    exact div_nonneg (sum_nonneg fun g _ =>
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha g)) (by linarith only [hb g]))
        (sq_nonneg _)) (Nat.cast_nonneg _)
  linarith only [hn,hp]

end
end Leech24.Simplex
