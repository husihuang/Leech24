import Leech24.FlexibleAverage

/-!
# Two lower bounds on the synthesis map from sign choices and from entries
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Prepared.project (a : Prepared f t s) (x : Space) :
    signedTotal t x * total x ≤ q (synth f x) + 0.0000005*(total x)^2 := by
  let ε (i : Ax) : ℝ := if 0 ≤ x i then 1 else -1
  have hε (i : Ax) : |ε i| = 1 := by unfold ε; split <;> norm_num
  have hh (i : Ax) : x i * ε i = |x i| := by
    unfold ε
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  obtain ⟨p,hp,he⟩ := a.signs ε hε
  have ha : 2*⟪synth f x,p⟫ = signedTotal t x + s*total x := by
    rw [synth_apply,sum_inner,Finset.mul_sum,signedTotal,total,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,real_inner_comm p (f i),mul_left_comm,he,← mul_assoc,hh]
    ring
  have hb := q_nonneg (synth f x - total x • p)
  rw [q_sub,q_smul,real_inner_smul_right] at hb
  unfold room at hp
  linarith only [hb,congrArg (fun z : ℝ => total x*z) ha,
    mul_le_mul_of_nonneg_left hp (sq_nonneg (total x))]


theorem total_sq (x : Space) : (total x)^2 ≤ 24*q x := by
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
  simpa only [sq_abs,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,total,q_coord,Ax] using hh

theorem Prepared.raw_entry (a : Prepared f t s) (x : Space) (i j : Ax) :
    (if i = j then (1+2*t i)*(x i)^2 else 0) - charge t x i j ≤
      x i*x j*⟪f i,f j⟫ := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,a.norm,charge]
    have hh := congrArg (fun z : ℝ => t i*z) (sq_abs (x i))
    linarith only [hh]
  rw [if_neg he,charge]
  have hh := neg_le_abs (x i*x j*⟪f i,f j⟫)
  rw [abs_mul,abs_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (a.pair i j he) (by positivity : 0 ≤ |x i| * |x j|)]

theorem Prepared.spectral0 (a : Prepared f t s) (x : Space) :
    0.499994*q x + (∑ i, t i * (x i)^2) ≤ q (synth f x) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => a.raw_entry x i j
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    charge_sum,← q_sum] at he
  have ht : (∑ i, (1+2*t i)*(x i)^2) = q x + 2*∑ i, t i * (x i)^2 := by
    simp only [q_coord,add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← synth_apply,ht] at he
  linarith only [he,a.project x,total_sq x]

theorem Prepared.spectral_half (a : Prepared f t s) (x : Space) (h : 2*(x 0)^2 ≤ q x) :
    0.499994*q x ≤ q (synth f x) := by
  have he : 0 ≤ ∑ i, t i * (x i)^2 := by
    have hi := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (a.lower _ (Fin.succ_ne_zero i)) (sq_nonneg (x i.succ))
    rw [q_coord,Fin.sum_univ_succ] at h
    rw [← Finset.mul_sum] at hi
    rw [Fin.sum_univ_succ,a.first]
    linarith only [hi,mul_le_mul_of_nonneg_left h a.pos]
  exact (le_add_of_nonneg_right he).trans (a.spectral0 x)

end
end Leech24.Extraction.Flexible
