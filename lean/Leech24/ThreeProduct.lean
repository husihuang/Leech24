import Leech24.CenteredTerms

/-!
# Specializing the formal sign in (B7) at plus and minus one
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

open Polynomial

/-- The product at Y = character t. These two evaluations separate the two parities. -/
def productB (p : ℕ) (b : ZVec) (t : ℤ) : Polynomial ℤ :=
  ∏ i, (1 + C (character t) * (X^((p:ℤ)+b i).toNat + X^((p:ℤ)-b i).toNat))

theorem two_signs (p : ℕ) (x t : ℤ) :
    (1 + C (character t) * (X^((p:ℤ)+x).toNat + X^((p:ℤ)-x).toNat) : Polynomial ℤ) =
      ∑ j, C (character (t*move j)) * X^(changeAt p x j) := by
  have he : character (-t) = character t := by unfold character; split_ifs <;> omega
  have hz : character 0 = 1 := rfl
  rw [Fin.sum_univ_three]
  norm_num [move,changeAt,he,hz, show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  ring

theorem termsB (p : ℕ) (b : ZVec) (t : ℤ) :
    productB p b t =
      ∑ u : Choice, C (character (t*signB u)) * X^(degreeB p b u) := by
  unfold productB
  simp_rw [two_signs]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib,← map_prod,signB,mul_sum,char_sum,prod_pow_eq_pow_sum,degreeB]

theorem coeffB (p : ℕ) (b : ZVec) (t : ℤ) (d : ℕ) :
    (productB p b t).coeff d =
      ∑ u : Choice, if d = degreeB p b u then character (t*signB u) else 0 := by
  rw [termsB,finset_sum_coeff]
  exact sum_congr rfl fun _ _ => coeff_C_mul_X_pow _ _ _

theorem split_sign (a b : ℤ) :
    character (0*a) + character b * character (1*a) =
      2 * (if 2 ∣ a-b then 1 else 0) := by
  rw [zero_mul,one_mul,← char_sub]
  unfold character
  split_ifs <;> omega

end
end Leech24.Ternary
