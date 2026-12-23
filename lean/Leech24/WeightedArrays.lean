import Leech24.WeightOperator

/-!
# Contractions of the centered arrays recover the trace powers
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

theorem test2_cent (hw : ∑ i, w i = 0) : test2 w cent = specPow w 2 := by
  simp only [test2,eval_cent hw,eval_sq]

theorem test3_third (hw : ∑ i, w i = 0) : test3 w third = specPow w 3 := by
  simp only [test3,third,eval_sum,eval_left,eval_right,eval_cent' hw]
  exact sum_congr rfl fun i _ => by ring

theorem test4_fourth (hw : ∑ i, w i = 0) : test4 w fourth = specPow w 4 := by
  simp only [test4,fourth,eval_sum,eval_left,eval_right,eval_cent' hw]
  exact sum_congr rfl fun i _ => by ring

theorem test4_pairing (hw : ∑ i, w i = 0) : test4 w pairing = 3*specPow w 2^2 := by
  simp only [test4,pairing,eval_add,eval_left,eval_right,eval_cent hw,eval_sq]
  ring

theorem stat2 (b u : OB) (hd : ∑ i, d i = 0) (hw : ∑ i, w i = 0) :
    av (fun g => stat (diagonals (bil b d) u) w g^2) = kSecond d * specPow w 2 := by
  rw [← test2_joint,← test2_cent hw]
  simp only [test2,entry2 b u hd,eval_left]

theorem stat3 (b u : OB) (hd : ∑ i, d i = 0) (hw : ∑ i, w i = 0) :
    av (fun g => stat (diagonals (bil b d) u) w g^3) = kThird d * specPow w 3 := by
  rw [← test3_joint,← test3_third hw]
  simp only [test3,entry3 b u hd,eval_left]

theorem stat4 (b u : OB) (hd : ∑ i, d i = 0) (hw : ∑ i, w i = 0) :
    av (fun g => stat (diagonals (bil b d) u) w g^4) =
      3*kPair d*specPow w 2^2 + kFourth d*specPow w 4 := by
  rw [← test4_joint,mul_assoc (3:ℝ),mul_left_comm (3:ℝ),← test4_pairing hw,← test4_fourth hw]
  simp only [test4,entry4 b u hd,eval_add,eval_left]

end
end Leech24.Symmetry
