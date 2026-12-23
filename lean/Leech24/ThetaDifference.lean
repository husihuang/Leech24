import Leech24.Equation29

/-!
# Translating a theta bound to larger arguments
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short

variable {r t x y z m : ℝ}

def changeTerm (r t m x : ℝ) :=
  exp (-t*x) - exp (-(t-r)*m)*exp (-r*x)

theorem factored (r t m x : ℝ) :
    changeTerm r t m x = exp (-r*x)*(exp (-(t-r)*x) - exp (-(t-r)*m)) := by
  rw [changeTerm,mul_sub,← Real.exp_add (-r*x) (-(t-r)*x),mul_comm (exp (-r*x)) (exp (-(t-r)*m))]
  congr 2
  ring

theorem change_pos (ht : r ≤ t) (hx : x ≤ m) : 0 ≤ changeTerm r t m x := by
  rw [factored]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (sub_nonneg.mpr ht)))))

theorem change_neg (ht : r ≤ t) (hx : m ≤ x) : changeTerm r t m x ≤ 0 := by
  rw [factored]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (sub_nonneg.mpr ht)))))

theorem change_mono (hr : 0 ≤ r) (ht : r ≤ t) (hx : x ≤ y) (hy : y ≤ m) :
    changeTerm r t m y ≤ changeTerm r t m x := by
  have hle := neg_nonpos.mpr (sub_nonneg.mpr ht)
  rw [factored,factored]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hr)))
    (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx hle)) le_rfl)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy hle))) (Real.exp_pos _).le

theorem translate_point (hr : 0 ≤ r) (ht : r ≤ t) (hx : 4 ≤ x) :
    changeTerm r t 8 x ≤ changeTerm r t 8 (16/3)*weight x +
      (changeTerm r t 8 4 - changeTerm r t 8 (16/3))*shortWeight x := by
  have hp : 0 < x := by linarith
  rw [weight,if_neg hp.ne',shortWeight,if_congr (and_iff_right hp) rfl rfl]
  rcases lt_or_ge x 8 with hl|hl
  · rw [if_pos hl,mul_one]
    split
    next hu =>
      rw [mul_one,add_sub_cancel]
      exact change_mono hr ht hx hl.le
    next hu =>
      rw [mul_zero,add_zero]
      exact change_mono hr ht (not_lt.mp hu) hl.le
  rw [if_neg (not_lt.mpr hl),if_neg (by linarith : ¬ x < 16/3),mul_zero,add_zero]
  apply (change_neg ht hl).trans
  exact mul_nonneg (change_pos ht (by norm_num)) (by split <;> norm_num)

end
end Leech24.Auxiliary
