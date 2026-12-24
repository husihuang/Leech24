import Leech24.PhaseScalar
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform majorant on the two one-dimensional tails
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def tail (m : ℕ) : ℝ := 1/10^12 * (1/2)^m

theorem tail_sum : HasSum tail (2/10^12) := by
  have he := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_left (1/10^12)
  unfold tail
  norm_num at he ⊢
  exact he

theorem exp_major (k : ℕ) : Real.exp (-32-(k:ℝ)) ≤ tail k := by
  have h : 5/2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₁ : 10^12 ≤ Real.exp 32 := by
    rw [show (32:ℝ) = (32:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h _)
  have h₂ : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₃ : Real.exp (-32) ≤ 1/10^12 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₁
  rw [sub_eq_add_neg,Real.exp_add,show -(k:ℝ) = (k:ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact mul_le_mul h₃ (pow_le_pow_left₀ (Real.exp_pos _).le h₂ _) (by positivity) (by norm_num)

theorem scalar_tail (t : Test) (j : ℕ) {l : ℕ} {n m : ℤ} (hl : 7 ≤ l)
    (hn : -12 ≤ n ∧ n ≤ 12) {k : ℕ} (hm : m = k+5 ∨ m = -((k:ℤ)+5)) :
    ‖scalar t j l n m‖ ≤ tail k := by
  rw [scalar_norm]
  apply le_trans _ (exp_major k)
  apply Real.exp_le_exp.mpr
  have h : 2 ≤ pi*((l:ℝ)/8) := by
    have hl' : (7:ℝ) ≤ l := by exact_mod_cast hl
    exact le_trans (by norm_num : (2:ℝ) ≤ 3*(7/8))
      (mul_le_mul Real.pi_gt_three.le (by linarith) (by norm_num) Real.pi_pos.le)
  have hn' : -(12:ℝ) ≤ n ∧ (n:ℝ) ≤ 12 := by exact_mod_cast hn
  have hk : (0:ℝ) ≤ k := by positivity
  have hh : ((k:ℝ)+4)^2 ≤ ((m:ℝ)+n/12)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ k+4),le_abs]
    rcases hm with he|he <;> rw [he] <;> push_cast
    · left;linarith [hn'.1]
    right;linarith [hn'.2]
  rw [neg_mul,neg_mul]
  have hu := mul_le_mul h hh (sq_nonneg _) (by positivity)
  nlinarith only [hu,hk,sq_nonneg (k:ℝ)]

end
end Leech24.PhaseTest
