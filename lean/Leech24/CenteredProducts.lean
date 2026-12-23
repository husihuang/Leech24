import Leech24.CenteredAxis
import Leech24.QuarticUniqueness

/-!
# Centered third and fourth arrays and the three pair contractions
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

def third (i j l : Ax) := ∑ t, cent i t * cent j t * cent l t
def fourth (i j l t : Ax) := ∑ a, cent i a * cent j a * cent l a * cent t a
def pairing (i j l t : Ax) :=
  cent i j * cent l t + cent i l * cent j t + cent i t * cent j l

theorem third_perm (e : Equiv.Perm Ax) (i j l : Ax) :
    third (e i) (e j) (e l) = third i j l := by
  rw [third,← Equiv.sum_comp e]; simp only [cent_perm,third]

theorem fourth_perm (e : Equiv.Perm Ax) (i j l t : Ax) :
    fourth (e i) (e j) (e l) (e t) = fourth i j l t := by
  rw [fourth,← Equiv.sum_comp e]; simp only [cent_perm,fourth]

theorem pairing_perm (e : Equiv.Perm Ax) (i j l t : Ax) :
    pairing (e i) (e j) (e l) (e t) = pairing i j l t := by
  simp [pairing]

theorem third_last (i j : Ax) : ∑ l, third i j l = 0 := by
  unfold third
  rw [sum_comm]
  simp only [← mul_sum,sum_cent,mul_zero,sum_const_zero]

theorem fourth_last (i j l : Ax) : ∑ t, fourth i j l t = 0 := by
  unfold fourth
  rw [sum_comm]
  simp only [← mul_sum,sum_cent,mul_zero,sum_const_zero]

theorem pairing_last (i j l : Ax) : ∑ t, pairing i j l t = 0 := by
  simp [pairing,sum_add_distrib,← mul_sum,← sum_mul]

theorem third_diag (i : Ax) : third i i i = axisValue 3 := by
  rw [← cent_moment i,third]
  exact sum_congr rfl fun _ _ => by ring

theorem fourth_diag (i : Ax) : fourth i i i i = axisValue 4 := by
  rw [← cent_moment i,fourth]
  exact sum_congr rfl fun _ _ => by ring

theorem pairing_diag (i : Ax) : pairing i i i i = 3*(23/24)^2 := by norm_num [pairing]

theorem fourth_diff (hi : i ≠ j) : difference fourth i j = 2 := by
  rw [← cent_difference hi]
  simp only [difference,fourth,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pairing_diff (hi : i ≠ j) : difference pairing i j = 12 := by
  norm_num [difference,pairing,cent_off hi,cent_off hi.symm]

end
end Leech24.Symmetry
