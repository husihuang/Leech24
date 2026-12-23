import Leech24.MarkedPoisson
import Leech24.ThetaTranslate

/-!
# Transport of the upper estimate with the selected weight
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

theorem translate_marked {m : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hx : 4 ≤ x) (hm : Allowed x m) :
    changeTerm r t 8 x ≤ changeTerm r t 8 (16/3)*m +
      (changeTerm r t 8 4 - changeTerm r t 8 (16/3))*shortWeight x := by
  have hp : 0 < x := by linarith
  rw [shortWeight,if_congr (and_iff_right hp) rfl rfl]
  rcases lt_or_ge x 8 with hl|hl
  · rw [hm.below hl,mul_one]
    split
    next hu =>
      rw [mul_one,add_sub_cancel]
      exact change_mono hr ht hx hl.le
    next hu =>
      rw [mul_zero,add_zero]
      exact change_mono hr ht (not_lt.mp hu) hl.le
  rw [if_neg (by linarith : ¬ x < 16/3),mul_zero,add_zero]
  apply (change_neg ht hl).trans
  exact mul_nonneg (change_pos ht (by norm_num)) (by rcases hm.cases with he|he <;> norm_num [he])

theorem MarkedSource.increase_le (h : MarkedSource D j ρ) (hr : 0 < r) (ht : r ≤ t) :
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
  obtain ⟨m,hc,hz,ha⟩ := h.classes
  have hm := (he.add (hc.mul_left (changeTerm r t 8 (16/3)))).add
    (hn'.mul_left (changeTerm r t 8 4 - changeTerm r t 8 (16/3)))
  have hp : changeTerm r t 8 (16/3) ≤ changeTerm r t 8 4 :=
    change_mono hr.le ht (by norm_num) (by norm_num)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hp)))
  apply hasSum_le _ hs hm
  intro v
  rw [damping,if_neg hj]
  split
  next hv => subst v; simp [hz,shortWeight]
  next hv =>
    rw [zero_add]
    exact translate_marked hr.le ht (h.min _ v.property (fun hzero => hv (Subtype.ext hzero))) (ha v hv)

theorem MarkedSource.translated (h : MarkedSource D j ρ) {r t U : ℝ} (hr : 0 < r) (ht : r ≤ t)
    (hu : normalized D j ρ r ≤ U) :
    normalized D j ρ t ≤ (factor j:ℝ)*adjust j t +
      (U - (factor j:ℝ)*adjust j r)*decay j r t := by
  have hp : 0 < (multiplier j:ℝ) := by rw [mult_cast]; positivity
  have hk : (multiplier j:ℝ)/ρ ≤ (factor j:ℝ) := by
    rw [factor,Rat.cast_div,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
    exact div_le_div_of_nonneg_left hp.le (by norm_num) h.pos.le
  have hh := mul_le_mul_of_nonneg_left (h.increase_le hr ht) (div_pos hp h.rpos).le
  have hn := hh.trans (mul_le_mul_of_nonneg_right hk (increase_nonneg j hr ht))
  have hd : 0 ≤ decay j r t := (Real.exp_pos _).le
  rw [increase] at hn
  rw [normalized] at hu ⊢
  simp only [div_eq_mul_inv] at hn hu ⊢
  linarith only [hn,mul_le_mul_of_nonneg_right hu hd]

def Seed.MarkedValid (j : ℕ) (s : Seed) : Prop :=
  ∀ (D : Submodule ℤ Space) [DiscreteTopology D] [IsZLattice ℝ D]
    (ρ : ℝ), MarkedSource D j ρ → normalized D j ρ s.r ≤ (s.u:ℝ)

end
end Leech24.Auxiliary
