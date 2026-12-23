import Leech24.TraceCaps

/-!
# A uniform quadratic remainder bound in the frame estimate
-/
namespace Leech24.Extraction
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
      13/10*(4*s - (2*r*(tr t+24*s)-r^2*(23+tr t+s))) := by
  have hg := Finset.sum_le_sum (s := Finset.univ)
    (fun i : Fin 23 => fun _ => a.point_gap hr i.succ)
  change (∑ i, ((1-r)*tail t i+(s-r))^2) ≤
    ∑ i, (13/10)*(1-r)^2*(price s (tail t i)-line r s (tail t i)) at hg
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,a.sum_line] at hg
  have hh := (a.variance (1-r) (s-r)).trans hg
  rw [mul_comm (13/10:ℝ),mul_assoc] at hh
  have hl := le_of_mul_le_mul_left hh (show 0 < (1-r)^2 from sq_pos_of_pos (by linarith))
  linarith only [hl,a.sum_price]

def varianceBound (d U T : ℝ) :=
  d^2 + (T+d)^2/23 + 13/10*(4*d - (T+24*d)^2/(23+U+d))

theorem Prepared.var_bound (a : Prepared f t s) (hd : s ≤ d) (hd' : d ≤ 1/100)
    (hu : tr t ≤ U) : sqs t ≤ varianceBound d U (tr t) := by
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
  linarith only [a.variance_estimate hr,hh,mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hu),
    pow_le_pow_left₀ hs hd 2,pow_le_pow_left₀ (add_nonneg ht hs) (add_le_add_left hd (tr t)) 2]

end
end Leech24.Extraction
