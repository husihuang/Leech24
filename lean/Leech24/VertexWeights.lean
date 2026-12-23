import Leech24.VertexOperator
import Leech24.LogCosts

/-!
# Weighted logarithms, variance and the entropy cost
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real

theorem av_pos {f : Nodes} (hf : ∀ i, 0 < f i) : 0 < av f :=
  div_pos (Finset.sum_pos (fun i _ => hf i) Finset.univ_nonempty) (by norm_num)

theorem weighted_log {w A : Nodes} (hw : ∀ i, 0 < w i) (hs : av w = 1)
    (hA : ∀ i, 0 < A i) :
    av (fun i => w i * log (A i)) - av (fun i => w i * log (w i)) ≤ log (av A) := by
  have ha := av_pos hA
  have hi i : w i * log (A i) - w i * log (w i) ≤
      A i / av A - w i + log (av A) * w i := by
    have hi := hw i
    have h := hA i
    have hh := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < A i / (w i * av A) by positivity)) hi.le
    rw [log_div h.ne' (by positivity),log_mul hi.ne' ha.ne',mul_sub,mul_sub,
      show w i * (A i / (w i * av A)) = A i / av A by field_simp] at hh
    linarith
  have hr := av_mono hi
  rw [av_sub,av_add,av_sub,av_div,av_mul,hs,div_self ha.ne',sub_self,zero_add,mul_one] at hr
  exact hr

theorem plain_log {A : Nodes} (hA : ∀ i, 0 < A i) :
    av (fun i => log (A i)) ≤ log (av A) := by
  simpa only [log_one,one_mul,av_const,sub_zero] using
    weighted_log (w := fun _ => 1) (fun _ => one_pos) (av_const _) hA

namespace Diagram
variable (P : Diagram)

theorem av_centered : av P.centered = 0 := by
  unfold centered
  rw [av_add,av_const,P.av_h,neg_add_cancel]

theorem centered_sq : av (fun i => P.centered i ^ 2) = P.H₂-P.D^2 := by
  have he i : P.centered i ^ 2 = P.h i ^ 2 + (2*P.D)*P.h i + P.D^2 := by
    unfold centered; ring
  simp only [he,av_add,av_mul,av_const,P.av_h,H₂]
  ring

theorem D_sq : P.D^2 ≤ P.H₂ := sub_nonneg.mp
  (P.centered_sq ▸ (av_nonneg (f := fun i => P.centered i ^ 2) fun _ => sq_nonneg _))

theorem weight_dev (i : Node) : θ*P.centered i ≤ 0.882 := by
  unfold θ centered
  linarith [(P.h_bounds i).2,P.D_le]

theorem weight_pos (i : Node) : 0 < P.weight i := by
  unfold weight
  linarith [P.weight_dev i]

theorem av_weight : av P.weight = 1 := by
  unfold weight
  rw [av_sub,av_mul,av_const,P.av_centered,mul_zero,sub_zero]

theorem weight_h : av (fun i => P.weight i * P.h i) = -P.D - θ*(P.H₂-P.D^2) := by
  have he i : P.weight i * P.h i = P.h i - θ*(P.h i^2 + P.D*P.h i) := by
    unfold weight centered; ring
  simp only [he,av_sub,av_mul,av_add,P.av_h,H₂]
  ring

theorem entropy_bound :
    av (fun i => P.weight i * log (P.weight i)) ≤ 0.82*θ^2*(P.H₂-P.D^2) := by
  have hi i : P.weight i * log (P.weight i) ≤ 0.82*θ^2*P.centered i^2 - θ*P.centered i := by
    unfold weight
    linarith [LogBounds.entropy_log (P.weight_dev i)]
  have he := av_mono hi
  rw [av_sub,av_mul,av_mul,P.centered_sq,P.av_centered,mul_zero,sub_zero] at he
  exact he

theorem weight_RY :
    av (fun i => P.weight i * P.RY i) ≤
    av (fun i => P.S i*P.h i) + 1.69*θ*P.H₂ := by
  have he i : P.weight i * P.RY i =
      P.RY i - θ*(∑ j, P.centered i * P.h j * P.Y i j) := by
    rw [weight,sub_mul,one_mul,mul_assoc]
    congr 2
    rw [RY,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs : av (fun i => ∑ j, P.centered i * P.h j * P.Y i j) =
      form P.Y P.centered P.h / 25 := rfl
  simp only [he,av_sub,av_mul,hs,P.av_RY]
  have hu : sqSum P.centered /25 = P.H₂-P.D^2 := P.centered_sq
  have hv : sqSum P.h /25 = P.H₂ := rfl
  unfold θ
  linarith [P.Y_bilinear P.centered P.h,sq_nonneg P.D]

end Diagram

end
end Leech24.Angle
