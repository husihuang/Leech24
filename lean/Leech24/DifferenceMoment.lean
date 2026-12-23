import Leech24.PerpTrace
import Leech24.CrossDifference
import Leech24.QuadMoments

/-!
# A two-axis evaluation of the quartic invariant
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

theorem perp_formula (b u : OB) (d : Ax → ℝ) (i : Ax) (g : Aut) :
    perpSq (bil b d) u i g =
    valQ (bil b (fun t => d t^2)) (u i) g - valQ (bil b d) (u i) g ^2 := by
  apply eq_sub_iff_add_eq.mpr
  rw [perpSq,valQ_eq b (fun t => d t^2),← op_sum b d _ (u.map g.val)]
  exact sum_erase_add _ (fun j => cross (bil b d) (u i) (u j) g ^ 2) (mem_univ i)

theorem av_variance (X Y : Aut → ℝ) :
    av (fun g => (Y g - X g^2)^2) =
    av (fun g => Y g^2) - 2 * av (fun g => Y g * X g^2) + av (fun g => X g^4) := by
  rw [← av_mul,← av_sub,← av_add]
  apply av_congr; intro g; ring

theorem perp_eval (b u : OB) (hd : ∑ i, d i = 0) (i : Ax) :
    av (fun g => perpSq (bil b d) u i g ^2) = m₂₂ d - 2*m₂₁ d + m₄ d := by
  simp_rw [perp_formula]
  rw [av_variance (valQ (bil b d) (u i)) (valQ (bil b (fun t => d t^2)) (u i))]
  rw [shell_power _ _ (unit_axis u i) (by decide),shell_triple _ _ _ (unit_axis u i),
    shell_power _ _ (unit_axis u i) (by decide)]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (square_second b d)
    (congrArg (fun z => 2*z) (centered_mixed b hd))) (centered_fourth b hd)

def offValue (d : Ax → ℝ) := 48/(23*25) * (m₂₂ d - 2*m₂₁ d + m₄ d)

theorem diff_fourth (b u : OB) (hd : ∑ i, d i = 0) (hi : i ≠ j) :
    av (fun g => (valQ (bil b d) (u i) g - valQ (bil b d) (u j) g)^4) = offValue d := by
  rw [rotated_diff (bil_sym b d) (unit_axis u i) (unit_axis u j) (axes_orth u hi)]
  have he := perp_total (bil_sym b d) u hi.symm
  rw [perp_eval b u hd] at he
  unfold offValue
  linarith only [he]

end
end Leech24.Symmetry
