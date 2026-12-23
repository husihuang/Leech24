import Leech24.FrameVariance

/-!
# A second-moment estimate linear in the trace at the origin
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

theorem Prepared.tail_budget (a : Prepared f t s) (j : Fin 23) :
    tail t j ≤ tr t - 21*s := by
  let S := Finset.univ.erase j
  have hh : S.card = 22 := by simp [S,Finset.card_erase_of_mem]
  have hn : (∑ _i ∈ S, s) ≤ ∑ i ∈ S, tail t i := Finset.sum_le_sum fun k _ => a.tail_lower k
  rw [Finset.sum_const,hh,nsmul_eq_mul,Nat.cast_ofNat] at hn
  unfold S at hn
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),a.trace_eq] at hn
  linarith only [hn]

theorem Prepared.small_moment (a : Prepared f t s) :
    sqs t ≤ 4*s + 2*s*tr t - 108*s^2 := by
  have hb : 0 ≤ 1+tr t-21*s := by linarith [a.trace_min,a.pos]
  have hi (i : Fin 23) : (1*tail t i+s)^2 ≤
      (1+tr t-21*s)*price s (tail t i) := by
    have hh : 0 < 1+tail t i := a.den _
    rw [one_mul]
    calc
      _ = (1+tail t i)*price s (tail t i) := by rw [price,mul_div_cancel₀ _ hh.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [a.tail_budget i])
        (by unfold price; positivity)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [a.squares_sum,← Finset.mul_sum] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left a.sum_price hb]

def costBound (t : Ax → ℝ) := 12*sqs t + (tr t)^2/2

theorem Prepared.small_cost (a : Prepared f t s) (h : tr t ≤ 22/100) :
    costBound t ≤ 2532/1000*tr t := by
  unfold costBound
  linarith only [a.small_moment,mul_le_mul_of_nonneg_right a.small a.trace_pos,
    mul_le_mul_of_nonneg_right h a.trace_pos,a.trace_min,a.trace_pos,sq_nonneg s]

end
end Leech24.Extraction
