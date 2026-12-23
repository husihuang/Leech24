import Leech24.FlexibleTrace

/-!
# A quadratic variance estimate with an explicit allowance
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

theorem Prepared.point_gap (a : Prepared f t s) (hr : r ≤ 43/1000) (i : Ax) :
    ((1-r)*t i+(s-r))^2 ≤ (13/10)*(1-r)^2*(price s (t i)-line r s (t i)) := by
  have ha := price_gap (a.den i) r s
  have hb : 0 ≤ price s (t i)-line r s (t i) :=
    nonneg_of_mul_nonneg_right (by rw [ha]; positivity) (a.den i)
  rw [← ha]
  apply mul_le_mul_of_nonneg_right _ hb
  nlinarith only [hr,a.tight i,sq_nonneg (r-43/1000)]

theorem Prepared.variance_estimate (a : Prepared f t s) (hr : r ≤ 43/1000) :
    sqs t ≤ s^2+(tr t+s)^2/23+
      13/10*(4*room s - (2*r*(tr t+24*s)-r^2*(23+tr t+s))) := by
  have hg := Finset.sum_le_sum (s := Finset.univ)
    (fun i : Fin 23 => fun _ => a.point_gap hr i.succ)
  change (∑ i, ((1-r)*tail t i+(s-r))^2) ≤
    ∑ i, (13/10)*(1-r)^2*(price s (tail t i)-line r s (tail t i)) at hg
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,a.sum_line] at hg
  have hh := (a.variance (1-r) (s-r)).trans hg
  rw [mul_comm (13/10:ℝ),mul_assoc] at hh
  have hl := le_of_mul_le_mul_left hh (show 0 < (1-r)^2 from sq_pos_of_pos (by linarith))
  linarith only [hl,a.sum_price]

theorem Prepared.var_bound (a : Prepared f t s) (hd : s ≤ d) (hd' : d ≤ 1/100)
    (hu : tr t ≤ U) : sqs t ≤ varianceBound d U (tr t) + 0.0000026 := by
  have hs := a.pos
  have ht := a.trace_pos
  have hu' := ht.trans hu
  have hdp := hs.trans hd
  have hb : 0 < 23+U+d := by positivity
  let r := (tr t + 24*d)/(23+U+d)
  have hr : r ≤ 43/1000 := (div_le_iff₀ hb).mpr (by linarith [a.trace_global])
  have hh := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ 4-48*r+r^2 by linarith [sq_nonneg r])
  have hv : 2*r*(tr t+24*d)-r^2*(23+U+d) = (tr t+24*d)^2/(23+U+d) := by
    unfold r; field_simp; ring
  unfold varianceBound
  rw [← hv]
  have hm := a.variance_estimate hr
  unfold room at hm
  linarith only [hm,hh,mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hu),
    pow_le_pow_left₀ hs hd 2,pow_le_pow_left₀ (add_nonneg ht hs) (add_le_add_left hd (tr t)) 2]

theorem Prepared.tail_budget (a : Prepared f t s) (j : Fin 23) :
    tail t j ≤ tr t - 21*s := by
  let S := Finset.univ.erase j
  have hh : S.card = 22 := by simp [S,Finset.card_erase_of_mem]
  have hn : (∑ _i ∈ S, s) ≤ ∑ i ∈ S, tail t i := Finset.sum_le_sum fun k _ => a.tail_lower k
  rw [Finset.sum_const,hh,nsmul_eq_mul,Nat.cast_ofNat] at hn
  unfold S at hn
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),a.trace_eq] at hn
  linarith only [hn]

theorem Prepared.small_moment (a : Prepared f t s) (h : tr t ≤ 0.3) :
    sqs t ≤ 4*s + 2*s*tr t - 108*s^2 + 0.0000026 := by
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
  have hv := a.sum_price
  unfold room at hv
  linarith only [ht,h,a.pos,mul_le_mul_of_nonneg_left hv hb]

theorem Prepared.small_cost (a : Prepared f t s) (h : tr t ≤ 22/100) :
    costBound t ≤ 2532/1000*tr t + 0.0000312 := by
  unfold costBound
  linarith only [a.small_moment (by linarith only [h]),mul_le_mul_of_nonneg_right a.small a.trace_pos,
    mul_le_mul_of_nonneg_right h a.trace_pos,a.trace_min,a.trace_pos,sq_nonneg s]

end
end Leech24.Extraction.Flexible
