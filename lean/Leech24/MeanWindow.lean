import Leech24.PriceShift

/-!
# Extending the negative-mean certificate across zero
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset Rigidity
variable {r n : ℕ} [NeZero n] {i j k : Fin n}
  {g f p d w : Fin n → ℝ} {B ε m : ℝ}
  {v : Turn n} {M : Mask n} {F : Form} {z : Fin n → ℤ} {X : Atlas n}
  {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

def Extends (M : Mask n) (F : Form) (m : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1/20 → F.P.atSite 0 ≤
    F.P.atSite x + M.base.slope*x + 15600000*m*x

def Slack (n : ℕ) [NeZero n] (F : Form) (m : ℝ) :=
  0 ≤ m ∧ ∃ M : Mask n, M.Valid F (fun _ => 0) true ∧ Extends M F m

theorem Slack.loss (h : Slack n F m) (hl : ∀ i, -4.6 ≤ d i)
    (he : 0 ≤ ε) (hu : ε ≤ 1/20) (hd : mean d ≤ ε) :
    F.level - m*ε < F.score d := by
  obtain ⟨hm,M,hM,hx⟩ := h
  rcases le_or_gt (mean d) 0 with hv|hv
  · exact (sub_le_self _ (mul_nonneg hm he)).trans_lt (hM.bad hl hv)
  have hh := hM.1.sound (x := 0) (by norm_num) (fun _ => le_rfl)
  rw [mul_zero,add_zero] at hh
  have hb := mul_le_mul_of_nonneg_left (hh.trans (hx (mean d) hv.le (hd.trans hu))) (len_pos n).le
  have hp := sum_le_sum (s := univ) fun i _ =>
    (hM.2.1 i).1.sound (hl i) (by simp)
  have ha := sum_le_sum (s := univ) fun i _ =>
    (hM.2.1 i).2.1.sound (blend_lower hl i) (by simp)
  rw [sum_add_distrib] at hp ha
  have hs := hM.sum_linear d
  simp only [Int.cast_zero,zero_mul,sum_const_zero,mul_zero] at hs
  have hn : (n:ℝ)*F.threshold < (M.low:ℝ) := by exact_mod_cast hM.2.2
  rw [Mask.low,sum_add_distrib] at hn
  push_cast at hn
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)*15600000 by positivity)
  rw [← Form.normalize,Form.level,Form.raw,sum_add_distrib]
  linarith only [hn,hs,hp,ha,hb,mul_le_mul_of_nonneg_left hd
    (mul_nonneg (len_pos n).le hm)]

end
end Leech24.Cycles
