import Leech24.JointArrays

/-!
# Identification of the exchangeable diagonal arrays through degree four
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

variable {X : Ax → Aut → ℝ}

theorem diagonal_moment (b u : OB) (d : Ax → ℝ) (hn : n ≤ 4) (i : Ax) :
    av (fun g => diagonals (bil b d) u i g ^ n) = momentQ b d n :=
  shell_power b d (unit_axis u i) hn

theorem entry2 (b u : OB) (hd : ∑ i, d i = 0) (i j : Ax) :
    joint2 (diagonals (bil b d) u) i j = kSecond d * cent i j := by
  let X := diagonals (bil b d) u
  let F i j := joint2 X i j - kSecond d * cent i j
  apply sub_eq_zero.mp
  apply degree2_zero F _ _ _ i j
  · intro e i j
    unfold F X
    rw [joint2_perm (bil_sym b d),cent_perm]
  · intro i
    simp only [F,X,sum_sub_distrib,← mul_sum,joint2_last (balanced b u hd),
      cent_sum,mul_zero,sub_zero]
  intro i
  unfold F X
  rw [joint2_diag,diagonal_moment _ _ _ (by decide),centered_second b hd,
    k2_single,cent_diag,sub_self]

theorem entry3 (b u : OB) (hd : ∑ i, d i = 0) (i j l : Ax) :
    joint3 (diagonals (bil b d) u) i j l = kThird d * third i j l := by
  let X := diagonals (bil b d) u
  let F i j l := joint3 X i j l - kThird d * third i j l
  apply sub_eq_zero.mp
  apply degree3_zero F _ _ _ _ _ i j l
  · intro e i j l
    unfold F X
    rw [joint3_perm (bil_sym b d),third_perm]
  · intro i j l
    simp only [F,joint3,third,mul_left_comm,mul_assoc]
  · intro i j l
    simp only [F,joint3,third,mul_comm,mul_assoc]
  · intro i j
    simp only [F,X,sum_sub_distrib,← mul_sum,joint3_last (balanced b u hd),
      third_last,mul_zero,sub_zero]
  intro i
  unfold F X
  rw [joint3_diag,diagonal_moment _ _ _ (by decide),centered_third b hd,
    k3_single,third_diag,sub_self]

theorem difference_linear (X : Ax → Aut → ℝ) (i j : Ax) (A B : ℝ) :
    difference (fun i j l t => joint4 X i j l t - (A*pairing i j l t+B*fourth i j l t)) i j =
      difference (joint4 X) i j - (A*difference pairing i j + B*difference fourth i j) := by
  unfold difference
  ring

theorem entry4 (b u : OB) (hd : ∑ i, d i = 0) (i j l t : Ax) :
    joint4 (diagonals (bil b d) u) i j l t =
      kPair d * pairing i j l t + kFourth d * fourth i j l t := by
  let X := diagonals (bil b d) u
  let F i j l t := joint4 X i j l t - (kPair d * pairing i j l t + kFourth d * fourth i j l t)
  apply sub_eq_zero.mp
  apply degree4_zero F _ _ _ _ _ _ _ i j l t
  · intro e i j l t
    unfold F X
    rw [joint4_perm (bil_sym b d),pairing_perm,fourth_perm]
  · intro i j l t
    simp only [F,joint4,fourth,pairing,cent_sym,mul_comm,mul_left_comm,mul_assoc,
      add_comm,add_left_comm]
  · intro i j l t
    simp only [F,joint4,fourth,pairing,cent_sym,mul_comm,mul_left_comm,mul_assoc,
      add_comm]
  · intro i j l t
    simp only [F,joint4,fourth,pairing,cent_sym,mul_comm,mul_assoc,
      add_comm,add_left_comm]
  · intro i j l
    simp only [F,X,sum_sub_distrib,sum_add_distrib,← mul_sum,
      joint4_last (balanced b u hd),fourth_last,pairing_last,mul_zero,zero_add,sub_zero]
  · intro i
    unfold F X
    rw [joint4_diag,diagonal_moment _ _ _ (by decide),centered_fourth b hd,k4_single,
      pairing_diag,fourth_diag]
    ring
  intro i j h
  unfold F
  rw [difference_linear,joint4_diff,pairing_diff h,fourth_diff h]
  unfold X diagonals
  rw [diff_fourth b u hd h,k4_double]
  ring

end
end Leech24.Symmetry
