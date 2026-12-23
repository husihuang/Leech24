import Leech24.FlexibleAverage

/-!
# Trace and quadratic variation with the perturbed width
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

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

theorem Prepared.sum_line (a : Prepared f t s) (r : ℝ) :
    ∑ i, line r s (tail t i) = 2*r*(tr t+24*s) - r^2*(23+tr t+s) := by
  simp only [line,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,a.trace_eq]
  ring

theorem Prepared.trace_test (a : Prepared f t s) (r : ℝ) :
    2*r*(tr t+24*s) - r^2*(23+tr t+s) ≤ 4*room s := by
  rw [← a.sum_line]
  apply le_trans _ a.sum_price
  refine Finset.sum_le_sum fun i _ => sub_nonneg.mp ?_
  have hp : 0 < 1+tail t i := a.den _
  exact nonneg_of_mul_nonneg_right (by rw [price_gap hp]; positivity) hp

theorem Prepared.trace_sq (a : Prepared f t s) :
    (tr t+24*s)^2 ≤ 4*room s*(23+tr t+s) := by
  have hp : 0 < 23+tr t+s := by linarith only [a.pos,a.trace_pos]
  let r := (tr t+24*s)/(23+tr t+s)
  have he : r*(23+tr t+s) = tr t+24*s := div_mul_cancel₀ _ hp.ne'
  have hh := mul_le_mul_of_nonneg_right (a.trace_test r) hp.le
  linarith only [hh,congrArg (fun x : ℝ => 2*x*(tr t+24*s)-x^2) he]

theorem Prepared.trace_cap (a : Prepared f t s) (hd : s ≤ d) (hd' : d ≤ 1/100)
    (hu : 0 < U) (hu' : U ≤ 1)
    (h : 4*room d*(23+U+d) < (U+24*d)^2) : tr t < U := by
  by_contra! he
  have hx : 0 ≤ 92-44*U-572*(d+s)+4/2000000 := by linarith only [hu',hd,hd']
  have hy : 0 ≤ tr t+U+44*s-4/2000000 := by linarith only [he,hu,a.pos,a.floor]

  have ht := a.trace_sq
  unfold room at h ht
  linarith only [ht,h,mul_nonneg (sub_nonneg.mpr he) hy,mul_nonneg (sub_nonneg.mpr hd) hx]

theorem Prepared.trace_global (a : Prepared f t s) : tr t < 735/1000 :=
  a.trace_cap a.small le_rfl (by norm_num) (by norm_num) (by norm_num [room])

theorem Prepared.squares_sum (a : Prepared f t s) (u v : ℝ) :
    (∑ i, (u*tail t i + v)^2) =
      u^2*(sqs t-s^2) + 2*u*v*(tr t+s) + 23*v^2 := by
  have he (i : Fin 23) : (u*tail t i + v)^2 = u^2*(tail t i)^2 + 2*u*v*tail t i + v^2 := by ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,a.sqs_eq,a.trace_eq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem Prepared.variance (a : Prepared f t s) (u v : ℝ) :
    u^2*(sqs t-s^2-(tr t+s)^2/23) ≤ ∑ i, (u*tail t i+v)^2 := by
  rw [a.squares_sum]
  linarith only [sq_nonneg (u*(tr t+s)+23*v)]

theorem Prepared.var_pos (a : Prepared f t s) :
    0 ≤ sqs t-s^2-(tr t+s)^2/23 := by
  have ht := Finset.sum_nonneg (s := Finset.univ) fun i =>
    fun _ => sq_nonneg (1*tail t i - (tr t+s)/23)
  simp only [sub_eq_add_neg] at ht
  rw [a.squares_sum] at ht
  linarith only [ht]

end
end Leech24.Extraction.Flexible
