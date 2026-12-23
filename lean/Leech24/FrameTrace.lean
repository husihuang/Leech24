import Leech24.FrameTight

/-!
# Trace estimates from the supporting lines of the price function
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

def tr (t : Ax → ℝ) := ∑ i, t i
def sqs (t : Ax → ℝ) := ∑ i, t i ^ 2

theorem Prepared.trace_eq (a : Prepared f t s) : ∑ i, tail t i = tr t + s := by
  rw [tr,Fin.sum_univ_succ t,a.first]
  unfold tail; ring

theorem Prepared.sqs_eq (a : Prepared f t s) : ∑ i, (tail t i)^2 = sqs t - s^2 := by
  rw [sqs,Fin.sum_univ_succ (fun i : Ax => t i^2),a.first]
  unfold tail; ring

theorem Prepared.trace_min (a : Prepared f t s) : 22*s ≤ tr t := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => a.tail_lower i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    a.trace_eq] at hh
  linarith only [hh]

theorem Prepared.trace_pos (a : Prepared f t s) : 0 ≤ tr t := by
  linarith only [a.pos,a.trace_min]

def line (r s x : ℝ) := 2*r*(x+s)-r^2*(1+x)

theorem price_gap {x : ℝ} (hx : 0 < 1+x) (r s : ℝ) :
    (1+x)*(price s x-line r s x) = ((1-r)*x+(s-r))^2 := by
  unfold price line
  field_simp
  ring

theorem Prepared.sum_line (a : Prepared f t s) (r : ℝ) :
    ∑ i, line r s (tail t i) = 2*r*(tr t+24*s) - r^2*(23+tr t+s) := by
  simp only [line,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,a.trace_eq]
  ring

theorem Prepared.trace_test (a : Prepared f t s) (r : ℝ) :
    2*r*(tr t+24*s) - r^2*(23+tr t+s) ≤ 4*s := by
  rw [← a.sum_line]
  apply le_trans _ a.sum_price
  refine Finset.sum_le_sum fun i _ => sub_nonneg.mp ?_
  have hp : 0 < 1+tail t i := a.den _
  exact nonneg_of_mul_nonneg_right (by rw [price_gap hp]; positivity) hp

theorem Prepared.trace_sq (a : Prepared f t s) :
    (tr t+24*s)^2 ≤ 4*s*(23+tr t+s) := by
  have hp : 0 < 23+tr t+s := by linarith only [a.pos,a.trace_pos]
  let r := (tr t+24*s)/(23+tr t+s)
  have he : r*(23+tr t+s) = tr t+24*s := div_mul_cancel₀ _ hp.ne'
  have hh := mul_le_mul_of_nonneg_right (a.trace_test r) hp.le
  linarith only [hh,congrArg (fun x : ℝ => 2*x*(tr t+24*s)-x^2) he]

theorem Prepared.trace_max (a : Prepared f t s) :
    tr t ≤ 2*Real.sqrt (s*(23-22*s)) - 22*s := by
  have hp : 0 ≤ s*(23-22*s) := mul_nonneg a.pos (by linarith only [a.small])
  nlinarith only [a.trace_sq,a.trace_pos,a.pos,Real.sqrt_nonneg (s*(23-22*s)),
    Real.sq_sqrt hp]

end
end Leech24.Extraction
