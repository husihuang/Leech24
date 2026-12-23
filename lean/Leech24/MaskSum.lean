import Leech24.CycleCharge

/-!
# Recovering the dual inequality by summing the three scalar tests
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

variable {v : Turn n} {u : Fin n → ℤ}

variable {M : Mask n} {F : Form} {z : Fin n → ℤ} {s : Bool} {X : Atlas n}

namespace Mask.Valid

theorem sum_linear (h : M.Valid F z s) (d : Fin n → ℝ) :
    (n:ℝ)*M.base.slope*mean d +
      (∑ i, ((M.site i).slope:ℝ)*d i) +
      (∑ i, ((M.adj i).slope:ℝ)*blend d i) =
      1300000*(∑ i, (z i:ℝ)*d i) := by
  rw [blend_adj (fun i => ((M.adj i).slope:ℝ)) d,
    mul_comm (n:ℝ),mul_assoc,mean_total,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linarith only [congrArg (fun x : ℝ => x*d i) (h.slope i)]

theorem bound (h : M.Valid F z s) (hl : ∀ i, -4.6 ≤ d i) (hu : s = true → mean d ≤ 0) :
    (M.low:ℝ) ≤ F.raw d + 1300000*(∑ i, (z i:ℝ)*d i) := by
  have hb := mul_le_mul_of_nonneg_left (h.1.sound (mean_lower hl) hu) (len_pos n).le
  have hp := sum_le_sum (s := univ) fun i _ =>
    (h.2.1 i).1.sound (hl i) (by simp)
  have ha := sum_le_sum (s := univ) fun i _ =>
    (h.2.1 i).2.1.sound (blend_lower hl i) (by simp)
  rw [sum_add_distrib] at hp ha
  rw [Mask.low,Form.raw,sum_add_distrib,sum_add_distrib]
  push_cast
  linarith only [h.sum_linear d,hb,hp,ha]

theorem bad (h : M.Valid F (fun _ => 0) true) (hl : ∀ i, -4.6 ≤ d i) (hu : mean d ≤ 0) :
    F.level < F.score d := by
  have he := h.bound hl (fun _ => hu)
  simp only [Int.cast_zero,zero_mul,sum_const_zero,mul_zero,add_zero] at he
  have hn : (n:ℝ)*F.threshold < (M.low:ℝ) := by exact_mod_cast h.2.2
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)*15600000 by positivity)
  rw [← Form.normalize,Form.level]
  exact lt_of_eq_of_lt (by ring) (hn.trans_le he)

theorem good (h : M.Valid F z false) (hl : ∀ i, -4.6 ≤ d i) :
    0 < (codeRay z).price d (F.score d) := by
  have he := h.bound hl (by simp)
  have hn : (0:ℝ) < M.low := by exact_mod_cast (show 0 < M.low by simpa using h.2.2)
  rw [F.normalize] at he
  simp only [Ray.price,codeRay]
  linarith only [he,hn]

end Mask.Valid

end
end Leech24.Cycles
