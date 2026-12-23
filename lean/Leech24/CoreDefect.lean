import Leech24.WeightedPairs
import Leech24.RankWitness

/-!
# The contribution of the first twenty-four columns
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

structure Columns (f : Ax → Space) (t : Ax → ℝ) (s : ℝ)  : Prop extends Diagonal t s where
  norm : ∀ i, q (f i) = 1+t i
  pair : ∀ i j, i ≠ j → 2*|⟪f i,f j⟫| ≤ t i+t j

theorem pair_square {x y : ℝ} (h : 2*|x| ≤ y) : x^2 ≤ y^2/4 := by
  have he := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,sq_abs] at he
  linarith only [he]

theorem Columns.row (a : Columns f t s) (i : Ax) :
    (∑ j, c t i*c t j*⟪f i,f j⟫^2) ≤ (∑ j, c t i*c t j*((t i+t j)^2/4)) + c t i := by
  have hs (j : Ax) : c t i*c t j*⟪f i,f j⟫^2 ≤
      c t i*c t j*((t i+t j)^2/4) + if i = j then c t i else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,a.norm]
      linarith only [congrArg (fun x : ℝ => c t i*x) (a.split i)]
    rw [if_neg h,add_zero]
    exact mul_le_mul_of_nonneg_left (pair_square (a.pair i j h))
      (mul_pos (a.c_pos _) (a.c_pos _)).le
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)

theorem Columns.defect_upper (a : Columns f t s) :
    defect f (c t) ≤ (X₀ t*Z₀ t + Y₀ t^2)/2 := by
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ => a.row i
  rw [Finset.sum_add_distrib,sum_pair_sq] at ha
  have hb : 2*(∑ i, c t i * q (f i)) = (∑ i, c t i) + 24 := by
    have hh (i : Ax) : 2*(c t i * q (f i)) = c t i + 1 := by
      rw [a.norm]; linarith only [a.split i]
    rw [Finset.mul_sum]
    simp only [hh,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Ax,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  unfold defect
  linarith only [ha,hb]

end
end Leech24.Extraction
