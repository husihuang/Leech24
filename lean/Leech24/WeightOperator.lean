import Leech24.JointIdentification

/-!
# Contraction by a vector of weights commutes with finite averaging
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

def evalW (w f : Ax → ℝ) := ∑ i, w i * f i

theorem eval_add (w f h : Ax → ℝ) :
    evalW w (fun i => f i + h i) = evalW w f + evalW w h := by
  simp only [evalW,mul_add,sum_add_distrib]

theorem eval_left (w : Ax → ℝ) (a : ℝ) (f : Ax → ℝ) :
    evalW w (fun i => a*f i) = a*evalW w f := by
  rw [evalW,evalW,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem eval_right (w : Ax → ℝ) (a : ℝ) (f : Ax → ℝ) :
    evalW w (fun i => f i*a) = evalW w f*a := by
  simp only [evalW,sum_mul,mul_assoc]

theorem eval_av (w : Ax → ℝ) (X : Ax → Aut → ℝ) :
    evalW w (fun i => av fun g => X i g) = av (fun g => evalW w (fun i => X i g)) := by
  unfold evalW
  rw [av_sum univ (fun g i => w i*X i g)]
  exact sum_congr rfl (fun i _ => (av_mul _ _).symm)

theorem eval_sum {J : Type} (w : Ax → ℝ) (s : Finset J) (f : Ax → J → ℝ) :
    evalW w (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, evalW w (fun i => f i j) := by
  simp only [evalW,mul_sum]
  rw [sum_comm]

theorem eval_cent (hw : ∑ i, w i = 0) (i : Ax) :
    evalW w (fun j => cent i j) = w i := cent_pick hw _

theorem eval_cent' (hw : ∑ i, w i = 0) (i : Ax) :
    evalW w (fun j => cent j i) = w i := cent_hit hw _

theorem eval_sq (w : Ax → ℝ) : evalW w w = specPow w 2 := by
  simp only [evalW,specPow,sq]

def stat (X : Ax → Aut → ℝ) (w : Ax → ℝ) (g : Aut) :=
  evalW w (fun i => X i g)

def test2 (w : Ax → ℝ) (f : Ax → Ax → ℝ) :=
  evalW w fun i => evalW w fun j => f i j

theorem test2_joint (X : Ax → Aut → ℝ) (w : Ax → ℝ) :
    test2 w (joint2 X) = av (fun g => stat X w g ^ 2) := by
  simp only [test2,joint2,eval_av,eval_left,eval_right]
  apply av_congr; intro g; unfold stat; ring

def test3 (w : Ax → ℝ) (f : Ax → Ax → Ax → ℝ) :=
  evalW w fun i => evalW w fun j => evalW w fun l => f i j l

theorem test3_joint (X : Ax → Aut → ℝ) (w : Ax → ℝ) :
    test3 w (joint3 X) = av (fun g => stat X w g ^ 3) := by
  simp only [test3,joint3,eval_av,eval_left,eval_right]
  apply av_congr; intro g; unfold stat; ring

def test4 (w : Ax → ℝ) (f : Ax → Ax → Ax → Ax → ℝ) :=
  evalW w fun i => evalW w fun j => evalW w fun l => evalW w fun t => f i j l t

theorem test4_joint (X : Ax → Aut → ℝ) (w : Ax → ℝ) :
    test4 w (joint4 X) = av (fun g => stat X w g ^ 4) := by
  simp only [test4,joint4,eval_av,eval_left,eval_right]
  apply av_congr; intro g; unfold stat; ring

end
end Leech24.Symmetry
