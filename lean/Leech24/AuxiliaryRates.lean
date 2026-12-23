import Leech24.AuxiliaryChain

/-!
# Weighted theta values and exponential decay beyond the last interval
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

def psi (x : ℝ) : List (ℚ × ℚ) → ℝ
  | [] => 0
  | (r,v)::l => (v:ℝ)*exp (-(r:ℝ)*x) + psi x l

def total (l : List (ℚ × ℚ)) := (l.map Prod.snd).sum

def rates (b : ℚ) (l : List (ℚ × ℚ)) :=
  l.map (fun p => (Band.rate-b*p.1,p.2))

def decreasing (b : ℚ) (l : List (ℚ × ℚ)) :=
  l.all fun p => decide (Band.rate < b*p.1) && decide (0 ≤ p.2)

theorem psi_zero (l : List (ℚ × ℚ)) : psi 0 l = (total l:ℝ) := by
  induction l with
  | nil => simp [psi,total]
  | cons p l ih =>
    obtain ⟨r,v⟩ := p
    rw [psi,ih]
    simp [total]

theorem response_eq (l : List (ℚ × ℚ)) (b : ℚ) (x : ℝ) :
    response x (rates b l) = exp (p₀*x)*psi (b*x) l := by
  induction l with
  | nil => simp [rates,response,psi]
  | cons p l ih =>
    obtain ⟨r,v⟩ := p
    simp only [rates,List.map_cons,response,psi] at ih ⊢
    rw [ih,Rat.cast_sub,Rat.cast_mul,Band.cast_rate,
      show (p₀-(b:ℝ)*r)*x = p₀*x + -(r:ℝ)*(b*x) by ring,Real.exp_add]
    ring

theorem decreasing_le (hc : decreasing b l = true) (hx : 0 ≤ x) :
    response x (rates b l) ≤ (total l:ℝ) := by
  induction l with
  | nil => simp [rates,response,total]
  | cons p l ih =>
    obtain ⟨r,v⟩ := p
    simp only [decreasing,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hv : 0 ≤ (v:ℝ) := by exact_mod_cast hc.1.2
    have ht : ((Band.rate-b*r:ℚ):ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hc.1.1.le
    have hu := mul_le_of_le_one_right hv (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hx))
    simpa only [rates,List.map_cons,response,total,List.sum_cons,Rat.cast_add] using
      add_le_add hu (ih hc.2)

end
end Leech24.Auxiliary
