import Leech24.SmallTrace
import Leech24.FrameSpectrum
import Leech24.CenteredMoments

/-!
# The trace and squared Frobenius norm of the actual synthesis map
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {r d U T : ℝ}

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

end
end Leech24.Extraction
