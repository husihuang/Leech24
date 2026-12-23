import Leech24.SeedBook
import Leech24.FitProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Taylor polynomials of odd degree lie below the exponential
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

def sectionExp (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, x^i/(i.factorial:ℝ)

theorem next (n : ℕ) (x : ℝ) :
    sectionExp (n+1) x = sectionExp n x + x^n/(n.factorial:ℝ) :=
  Finset.sum_range_succ _ _

theorem section_zero (n : ℕ) : sectionExp (n+1) 0 = 1 := by
  induction n with
  | zero => simp [sectionExp]
  | succ n ih => rw [next,ih,zero_pow (by omega),zero_div,add_zero]

theorem derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (sectionExp (n+1)) (sectionExp n x) x := by
  induction n with
  | zero =>
    rw [show sectionExp (0+1) = fun _ => 1 by funext z; simp [sectionExp]]
    simpa [sectionExp] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have he : ((n+1:ℕ):ℝ)*x^((n+1)-1) / ((n+1).factorial:ℝ) =
        x^n / (n.factorial:ℝ) := by
      rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
      exact mul_div_mul_left _ _ (by positivity)
    have hh := ih.add (((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial:ℝ)))
    rw [he,← next] at hh
    rw [show sectionExp (n+1+1) = fun y => sectionExp (n+1) y + y^(n+1) / ((n+1).factorial:ℝ)
      from funext (next (n+1))]
    exact hh

theorem sign_of_nonpos (n : ℕ) {y : ℝ} (hy : y ≤ 0) :
    0 ≤ (-1:ℝ)^n*(exp y - sectionExp n y) := by
  induction n generalizing y with
  | zero => simpa [sectionExp] using (Real.exp_pos y).le
  | succ n ih =>
    let g := fun z => (-1:ℝ)^(n+1)*(exp z - sectionExp (n+1) z)
    have hd (z : ℝ) : HasDerivAt g ((-1:ℝ)^(n+1)*(exp z - sectionExp n z)) z :=
      ((Real.hasDerivAt_exp z).sub (derivative n z)).const_mul _
    have hm : AntitoneOn g (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv,pow_succ',mul_assoc,neg_one_mul]
      exact neg_nonpos.mpr (ih (Set.mem_Iic.mp (interior_subset hz)))
    have he : g 0 = 0 := by simp [g,section_zero]
    exact he ▸ hm (Set.mem_Iic.mpr hy) (Set.mem_Iic.mpr le_rfl) hy

theorem taylor29 (x : ℝ) : sectionExp 30 x ≤ exp x := by
  rcases le_total 0 x with hp|hn
  · exact Real.sum_le_exp_of_nonneg hp 30
  have hs := sign_of_nonpos 30 hn
  norm_num at hs
  exact hs

end
end Leech24.QuadraticFit
