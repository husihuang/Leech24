import Leech24.MomentConstants

/-!
# Matrix entries of the projection orthogonal to the all-ones vector
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

def cent (i j : Ax) : ℝ := (if i=j then 1 else 0) - 1/24

theorem cent_sym (i j : Ax) : cent i j = cent j i := by
  simp only [cent,eq_comm (a := i)]

@[simp] theorem cent_diag (i : Ax) : cent i i = 23/24 := by norm_num [cent]

theorem cent_off (h : i ≠ j) : cent i j = -1/24 := by norm_num [cent,h]

@[simp] theorem cent_perm (e : Equiv.Perm Ax) (i j : Ax) : cent (e i) (e j) = cent i j := by
  simp only [cent,Equiv.apply_eq_iff_eq]

@[simp] theorem cent_sum (i : Ax) : ∑ j, cent i j = 0 := by
  norm_num [cent,sum_sub_distrib,Ax]

@[simp] theorem sum_cent (i : Ax) : ∑ j, cent j i = 0 := by
  simpa only [cent_sym i] using cent_sum i

theorem cent_hit (hw : ∑ i, w i = 0) (i : Ax) : ∑ j, w j * cent j i = w i := by
  simp [cent,mul_sub,sum_sub_distrib,mul_ite,← sum_mul,hw]

theorem cent_pick (hw : ∑ i, w i = 0) (i : Ax) : ∑ j, w j * cent i j = w i := by
  simp_rw [cent_sym i]; exact cent_hit hw _

theorem cent_moment (i : Ax) (n : ℕ) : ∑ j, cent i j^n = axisValue n := by
  rw [← add_sum_erase _ _ (mem_univ i),cent_diag]
  unfold axisValue
  congr 1
  rw [sum_congr rfl (g := fun _ => ((-1:ℝ)/24)^n)
    (fun j hj => by rw [cent_off (mem_erase.mp hj).1.symm])]
  simp [Ax,card_erase_of_mem]

theorem cent_difference (h : i ≠ j) : ∑ l, (cent i l - cent j l)^4 = 2 := by
  rw [← sum_subset (subset_univ ({i,j} : Finset Ax)),sum_pair h]
  · rw [cent_diag,cent_diag,cent_off h,cent_off h.symm]; norm_num
  intro t _ ht
  rw [mem_insert,mem_singleton,not_or] at ht
  rw [cent_off (Ne.symm ht.1),cent_off (Ne.symm ht.2),sub_self]
  norm_num

end
end Leech24.Symmetry
