import Leech24.HighColumns

/-!
# Uniform entrywise bounds for the high-class frame
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem Balanced.dev (a : Balanced f t) : devDiag (synth f) = t := by
  funext i
  rw [devDiag,synth_basis,a.norm]
  ring

theorem Balanced.traceH (a : Balanced f t) : Frame.traceH (synth f) = tr t := by
  rw [Frame.traceH,a.dev]; rfl

theorem Balanced.trace_pos (a : Balanced f t) : 0 ≤ tr t := by
  have hh (i : Ax) : 0 ≤ t i + t (i+1) := by
    have hn : i ≠ i + 1 := by
      intro he
      exact (by decide : (0:Ax) ≠ 1) (add_left_cancel ((add_zero i).trans he))
    linarith only [a.pair i (i+1) hn,abs_nonneg ⟪f i,f (i+1)⟫]
  have ht := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_add_distrib,show (∑ i, t (i+1)) = ∑ i, t i from
    Equiv.sum_comp (Equiv.addRight 1) t] at ht
  unfold tr
  linarith

theorem Balanced.trace_bound (a : Balanced f t) : tr t ≤ 0.1632 := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a.upper i)
  norm_num [Ax,tr] at ht ⊢
  linarith

theorem Balanced.budget (a : Balanced f t) : Frame.budget (synth f) ≤ 0.1632 := by
  rw [Frame.budget,a.dev]
  refine le_trans (Finset.sum_le_sum fun i _ => max_le (a.upper i) (by norm_num)) ?_
  norm_num [Ax]

theorem Balanced.err_bound (a : Balanced f t) (i j : Ax) :
    err (synth f) (i,j)^2 ≤ 0.0068^2 := by
  rw [err_apply,synth_basis,synth_basis,coord_left,basis_at,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,a.norm]
    exact abs_le.mpr ⟨by linarith only [a.lower i],by linarith only [a.upper i]⟩
  rw [if_neg he,sub_zero]
  linarith only [a.pair i j he,a.upper i,a.upper j]

theorem Balanced.frob (a : Balanced f t) : frobSq (synth f) ≤ 0.1632^2 := by
  rw [frobSq,q,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => a.err_bound i j)))
  norm_num [Ax]

end
end Leech24.Extraction.Flexible
