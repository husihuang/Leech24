import Leech24.CountDefinitions
import Leech24.GridCongruence

/-!
# Recovering signed coefficients by exact integer arithmetic
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

theorem radix_pos : 0 < radix := by decide

theorem readDigit_core (z e c : ℤ) (j : ℕ) (hc : |c| ≤ 2*2^24)
    (he : 2*|e| < radix^j) (h : radix^(j+1) ∣ z-e-c*radix^j) :
    readDigit z j = c := by
  have hr : 0 < radix^j := pow_pos radix_pos _
  obtain ⟨t,ht⟩ := h
  have hq : 2*z+radix^j = 2*e+radix^j+(c+t*radix)*(2*radix^j) := by
    rw [pow_succ] at ht
    linear_combination 2*ht
  have h₀ := abs_le.mp (le_refl |e|)
  have h₁ : (2*e+radix^j)/(2*radix^j) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [readDigit,hq,Int.add_mul_ediv_right _ _ (by positivity),h₁,zero_add,
    add_right_comm c,Int.add_mul_emod_self_right,Int.emod_eq_of_lt]
  · ring
  · rw [abs_le] at hc; norm_num at hc; omega
  · rw [abs_le] at hc; norm_num [radix] at *; omega

variable {α : Type*} (s : Finset α) (w : α → ℤ) (d : α → ℕ)
  (hs : s.card ≤ 2^24) (hw : ∀ a ∈ s, |w a| ≤ 2)
include hs hw

theorem digit_low (j : ℕ) :
    2*|∑ a ∈ s, if d a < j then w a*radix^d a else 0| < radix^j := by
  cases j with
  | zero => simp
  | succ j =>
    have hr := radix_pos
    have h₁ : |∑ a ∈ s, if d a < j+1 then w a*radix^d a else 0| ≤
        ∑ _ ∈ s, 2*radix^j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      split
      next hh =>
        rw [abs_mul,abs_of_pos (pow_pos hr _)]
        exact mul_le_mul (hw a ha)
          (pow_le_pow_right₀ (show 1 ≤ radix by decide) (by omega)) (by positivity) (by decide)
      next => rw [abs_zero]; positivity
    rw [Finset.sum_const,nsmul_eq_mul] at h₁
    have hn : (s.card:ℤ) ≤ 2^24 := by exact_mod_cast hs
    have ht : 2*(s.card:ℤ)*2 < radix := by norm_num [radix] at *; omega
    rw [pow_succ,mul_comm (radix^j)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ 2 by decide))
    rw [← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right ht (pow_pos hr j)

theorem readDigit_sum (j : ℕ) :
    readDigit (∑ a ∈ s, w a*radix^d a) j = ∑ a ∈ s with d a = j, w a := by
  apply readDigit_core _ _ _ _ _ (digit_low s w d hs hw j)
  · rw [Finset.sum_filter,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun a _ => ?_)
    rcases lt_trichotomy (d a) j with h|h|h
    · simp [h,h.ne]
    · simp [h]
    · simp only [if_neg h.not_gt,if_neg h.ne',zero_mul,sub_zero]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a ha => hw a (Finset.mem_filter.mp ha).1).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast ((Finset.card_filter_le s _).trans hs)) (by decide)

end
end Leech24.Frame
