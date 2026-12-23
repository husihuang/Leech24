import Leech24.SpectralParts

/-!
# A lower bound on the positive cubes and comparison of the fourth powers
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

variable {l u c X Y p r₀ : ℝ}

def excessSq (d : Ax → ℝ) := max (specPow d 2 - 82) 0

theorem posPower_nn (d : Ax → ℝ) (n : ℕ) : 0 ≤ posPower d n :=
  sum_nonneg (fun _ _ => pow_nonneg (pos_nn _) _)

theorem cubic_test (d : Ax → ℝ) (y : ℝ) :
    0 ≤ posPower d 3 - (2*y)*posPower d 2 + y^2 * posMass d := by
  unfold posPower posMass
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  linarith only [mul_nonneg (pos_nn (d i)) (sq_nonneg (posPart (d i)-y))]

theorem cubic_lower (hm : posMass d ≤ 34.6) :
    posPower d 2 ^ 2 / 34.6 ≤ posPower d 3 := by
  have hh := cubic_test d (posPower d 2 / 34.6)
  have he := mul_le_mul_of_nonneg_left hm (sq_nonneg (posPower d 2 / 34.6))
  have hs := hh.trans (add_le_add (le_refl _) he)
  rw [← sub_nonneg]
  exact hs.trans_eq (by ring)

theorem quartic_upper (hl : 0 ≤ K) (hu : ∀ i, d i ≤ K) :
    posPower d 4 ≤ K*posPower d 3 := by
  unfold posPower
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [show (4:ℕ) = 3+1 by decide,pow_succ']
  exact mul_le_mul_of_nonneg_right (max_le (hu i) hl) (pow_nonneg (pos_nn _) _)

theorem caps.excess_le (h : caps d) (hd : ∑ i, d i = 0) (hu : ∀ i, d i ≤ K) :
    excessSq d ≤ pairSq K := by
  have he := h.variance hd hu
  unfold varD ceilingV at he
  apply max_le (by linarith)
  unfold pairSq; positivity

theorem caps.cube (h : caps d) (hd : ∑ i, d i = 0) :
    excessSq d ^ 2 / 34.6 ≤ posPower d 3 := by
  have hh := spec_split d 2 (by decide)
  norm_num at hh
  have he : excessSq d ≤ posPower d 2 := max_le
    (by linarith [(h.negative_bounds hd).1]) (posPower_nn d 2)
  apply le_trans _ (cubic_lower (h.mass hd))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) he 2) (by norm_num)

end
end Leech24.Rigidity
