import Leech24.FlexibleVariance
import Leech24.FrameCaps

/-!
# Trace and Frobenius caps on every Table 2 interval
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}
variable {B α : ℝ}

theorem Prepared.traceH (a : Prepared f t s) :
    Frame.traceH (synth f) = tr t := by rw [Frame.traceH,a.dev]; rfl

theorem Prepared.budget_eq (a : Prepared f t s) :
    budget (synth f) = tr t + s := by
  rw [budget,a.dev,Fin.sum_univ_succ,a.first,max_eq_right
    (show -s ≤ 0 by linarith [a.pos]),zero_add,← a.trace_eq]
  exact Finset.sum_congr rfl fun i _ => max_eq_left (a.pos.trans (a.tail_lower i))

theorem Prepared.err_sq (a : Prepared f t s) (i j : Ax) :
    err (synth f) (i,j) ^ 2 ≤ (t i + t j)^2/4 := by
  rw [err_apply,synth_basis,synth_basis,coord_left,basis_at]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,a.norm]
    exact le_of_eq (by ring)
  rw [if_neg he,sub_zero]
  exact pair_square (a.pair i j he)

theorem Prepared.frob (a : Prepared f t s) :
    frobSq (synth f) ≤ costBound t := by
  rw [frobSq,q,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => a.err_sq i j)))
  have hh (i : Ax) :
      ∑ j, (t i+t j)^2/4 = (24*(t i)^2 + 2*t i*tr t + sqs t)/4 := by
    simp only [add_sq,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show Fintype.card Ax = 24 from Fintype.card_fin _,Nat.cast_ofNat]
    rfl
  simp only [hh,← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show Fintype.card Ax = 24 from Fintype.card_fin _,Nat.cast_ofNat]
  unfold costBound tr sqs
  exact le_of_eq (by ring)

theorem Prepared.row (a : Prepared f t s)
    (hd : s ≤ d) (hd' : d ≤ 1/100) (hu : tr t ≤ U)
    (hα : 11/24 ≤ α) (hα' : α ≤ 1/2) (hb : 54*d + 0.0000312 ≤ B)
    (h₁ : envelope d U α (20*d) + 0.0000312 ≤ B) (h₂ : envelope d U α U + 0.0000312 ≤ B) :
    12*sqs t + α*(tr t)^2 ≤ B := by
  rcases le_total (tr t) (20*d) with hl|hl
  · have hh := a.small_cost (by linarith only [hl,hd'])
    unfold costBound at hh
    linarith only [a.trace_pos,hh,hl,hb,mul_le_mul_of_nonneg_right hα' (sq_nonneg (tr t))]
  have hh := interpolate (B := B-0.0000312) hα (a.pos.trans hd) (a.trace_pos.trans hu)
    (by linarith only [h₁]) (by linarith only [h₂]) hl hu
  unfold envelope at hh
  linarith only [hh,a.var_bound hd hd' hu]

theorem Prepared.cap {B : ℝ} (a : Prepared f t s)
    (hd : s ≤ d) (hd' : d ≤ 1/100) (hu : 0 < U) (hu' : U ≤ 1)
    (he : 4*room d*(23+U+d) < (U+24*d)^2) (hb : 54*d + 0.0000312 ≤ B)
    (h₁ : envelope d U (1/2) (20*d) + 0.0000312 ≤ B) (h₂ : envelope d U (1/2) U + 0.0000312 ≤ B) :
    tr t < U ∧ frobSq (synth f) ≤ B := by
  have hv := a.trace_cap hd hd' hu hu' he
  refine ⟨hv,a.frob.trans ?_⟩
  unfold costBound
  linarith only [a.row hd hd' hv.le (by norm_num) le_rfl hb h₁ h₂]

theorem Prepared.cap_11 (a : Prepared f t s) (hs : 8*s ≤ 11/1000) :
    tr t < 326/1000 ∧ frobSq (synth f) ≤ 119/1000 := by
  apply a.cap (d := 11/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_19 (a : Prepared f t s) (hs : 8*s ≤ 19/1000) :
    tr t < 415/1000 ∧ frobSq (synth f) ≤ 179/1000 := by
  apply a.cap (d := 19/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_30 (a : Prepared f t s) (hs : 8*s ≤ 30/1000) :
    tr t < 504/1000 ∧ frobSq (synth f) ≤ 264/1000 := by
  apply a.cap (d := 30/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_42 (a : Prepared f t s) (hs : 8*s ≤ 42/1000) :
    tr t < 578/1000 ∧ frobSq (synth f) ≤ 347/1000 := by
  apply a.cap (d := 42/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_45 (a : Prepared f t s) (hs : 8*s ≤ 45/1000) :
    tr t < 594/1000 ∧ frobSq (synth f) ≤ 368/1000 := by
  apply a.cap (d := 45/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_56 (a : Prepared f t s) (hs : 8*s ≤ 56/1000) :
    tr t < 646/1000 ∧ frobSq (synth f) ≤ 433/1000 := by
  apply a.cap (d := 56/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_58 (a : Prepared f t s) (hs : 8*s ≤ 58/1000) :
    tr t < 655/1000 ∧ frobSq (synth f) ≤ 446/1000 := by
  apply a.cap (d := 58/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_80 (a : Prepared f t s) (hs : 8*s ≤ 80/1000) :
    tr t < 735/1000 ∧ frobSq (synth f) ≤ 562/1000 := by
  apply a.cap (d := 80/8000) (by linarith only [hs]) <;> norm_num [envelope,varianceBound,room]

theorem Prepared.cap_30_coarse (a : Prepared f t s) (hs : 8*s ≤ 30/1000) :
    tr t < 504/1000 ∧ frobSq (synth f) ≤ 265/1000 :=
  ⟨(a.cap_30 hs).1,(a.cap_30 hs).2.trans (by norm_num)⟩

theorem Prepared.spread (a : Prepared f t s) : q (traceFree (synth f)) ≤ 546/1000 := by
  have ht : 12*sqs t + 11/24*(tr t)^2 ≤ 546/1000 := by
    apply a.row a.small le_rfl a.trace_global.le le_rfl <;> norm_num [envelope,varianceBound,room]
  rw [traceFree_norm,a.traceH]
  have hh := a.frob
  unfold costBound at hh
  linarith only [ht,hh]

end
end Leech24.Extraction.Flexible
