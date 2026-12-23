import Leech24.SpinMoments

/-!
# Positive character sums for the coset of an eighth root
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def affinePoly (c : Word) := (score c^2-4)*(score c^2-36)
def codePoly (c : Word) := score c^4-64*score c^2

theorem affine_expansion (c : Word) :
    affinePoly c = 864 + 192 * blockK Finset.univ 2 c + 24 * blockK Finset.univ 4 c := by
  unfold affinePoly
  linarith [score₂ c,score₄ c]

theorem code_expansion (c : Word) :
    codePoly c = 144 + 144 * blockK Finset.univ 2 c + 24 * blockK Finset.univ 4 c := by
  unfold codePoly
  linarith [score₂ c,score₄ c]

theorem joint_moment (C : Submodule (ZMod 2) Word) (a : Word) :
    3168 * Nat.card C ≤ 3 * ∑ c : C, affinePoly (a+c.val) +
      4 * ∑ c : C, codePoly c.val := by
  have h₂ := abs_le.mp (blockK_shift C Finset.univ 2 a)
  have h₄ := abs_le.mp (blockK_shift C Finset.univ 4 a)
  simp only [Nat.card_eq_fintype_card,affine_expansion,code_expansion,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith [h₂.1,h₄.1,h₄.2]

variable {N : Submodule ℤ Space}

theorem code_polynomial_upper (hm : DistanceEight N) (ho : (1:Word) ∈ code N) :
    ∑ c : code N, codePoly c.val ≤ 589824 := by
  let o : code N := ⟨1,ho⟩
  have ha (c : code N) : codePoly c.val ≤
      (if c=0 then 294912 else 0) + (if c=o then 294912 else 0) := by
    have hs : score 0 = 24 := by simp [score,wt]
    have ht : score 1 = -24 := by simpa [score,wt] using score_complement 0
    unfold codePoly
    split
    next h => rw [h,Submodule.coe_zero,hs]; split <;> norm_num
    next h =>
      split
      next he => rw [he,show o.val = 1 from rfl,ht]; norm_num
      next he =>
        have hu := score_gap hm ho c.property (fun hz => h (Subtype.ext hz))
          (fun hz => he (Subtype.ext hz))
        nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (score c.val))]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun c _ => ha c)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp
  norm_num

theorem affine_moment_lower (hm : DistanceEight N) (ho : (1:Word) ∈ code N)
    (hc : 1024 ≤ Nat.card (code N)) (a : Word) :
    294912 ≤ ∑ c : code N, affinePoly (a+c.val) := by
  have hl : (1024:ℝ) ≤ Nat.card (code N) := by exact_mod_cast hc
  linarith [joint_moment (code N) a, code_polynomial_upper hm ho]

end
end Leech24.Frame
