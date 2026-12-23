import Leech24.ThetaDifference

/-!
# The change in the normalized theta estimate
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

variable {r t : ℝ}
def damping (j : ℕ) : ℝ := if j = 10 then 4 else 8

def adjust (j : ℕ) (t : ℝ) :=
  if j = 10 then 1 else
  1 + (limit j:ℝ)*exp (-t*4) + ((mass j:ℝ)-limit j)*exp (-t*(16/3))

def decay (j : ℕ) (r t : ℝ) := exp (-(t-r)*damping j)

def increase (j : ℕ) (r t : ℝ) := adjust j t - decay j r t * adjust j r

theorem increase_low (r t : ℝ) : increase 10 r t = changeTerm r t 4 0 := by
  simp [increase,adjust,changeTerm,decay,damping]

theorem increase_high (hn : j ≠ 10) (r t : ℝ) :
    increase j r t = changeTerm r t 8 0 +
      changeTerm r t 8 (16/3)*(mass j:ℝ) +
      (changeTerm r t 8 4 - changeTerm r t 8 (16/3))*(limit j:ℝ) := by
  simp [increase,adjust,changeTerm,decay,damping,hn]
  ring

theorem increase_nonneg (j : ℕ) (hr : 0 < r) (ht : r ≤ t) : 0 ≤ increase j r t := by
  by_cases hn : j = 10
  · subst j
    rw [increase_low]; exact change_pos ht (by norm_num)
  rw [increase_high hn]
  have hm : 0 ≤ (mass j:ℝ) := by
    rw [mass_cast]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hl : 0 ≤ (limit j:ℝ) := by
    rw [limit_cast,Model.cap,Model.alpha]
    split <;> positivity
  exact add_nonneg (add_nonneg (change_pos ht (by norm_num))
    (mul_nonneg (change_pos ht (by norm_num)) hm))
    (mul_nonneg (sub_nonneg.mpr (change_mono hr.le ht (by norm_num) (by norm_num))) hl)

theorem Source.increase_le (h : Source D j ρ) (hr : 0 < r) (ht : r ≤ t) :
    thetaReal D t - decay j r t * thetaReal D r ≤ increase j r t := by
  have hs : HasSum (fun v : D => changeTerm r t (damping j) (q v.val))
      (thetaReal D t - decay j r t * thetaReal D r) :=
    (exp_sum D (hr.trans_le ht)).hasSum.sub ((exp_sum D hr).hasSum.mul_left (decay j r t))
  by_cases hj : j = 10
  · subst j
    rw [increase_low]
    have he : HasSum (fun v : D => if v = 0 then changeTerm r t 4 0 else 0)
        (changeTerm r t 4 0) := hasSum_ite_eq _ _
    apply hasSum_le _ hs he
    intro v
    split
    next hv => subst v; simp [damping]
    next hv => exact change_neg ht (h.min _ v.property (fun hz => hv (Subtype.ext hz)))
  rw [increase_high hj]
  obtain ⟨N,hn,hn'⟩ := h.short
  have he : HasSum (fun v : D => if v = 0 then changeTerm r t 8 0 else 0)
      (changeTerm r t 8 0) := hasSum_ite_eq _ _
  have hm := (he.add (h.classes.mul_left (changeTerm r t 8 (16/3)))).add
    (hn'.mul_left (changeTerm r t 8 4 - changeTerm r t 8 (16/3)))
  have hp : changeTerm r t 8 (16/3) ≤ changeTerm r t 8 4 :=
    change_mono hr.le ht (by norm_num) (by norm_num)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hp)))
  apply hasSum_le _ hs hm
  intro v
  rw [damping,if_neg hj]
  split
  next hv => subst v; simp [weight,shortWeight]
  next hv =>
    rw [zero_add]
    exact translate_point hr.le ht (h.min _ v.property (fun hz => hv (Subtype.ext hz)))

end
end Leech24.Auxiliary
