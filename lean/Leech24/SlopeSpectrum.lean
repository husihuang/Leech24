import Leech24.Allowable
import Leech24.RankCaps
import Leech24.SpectralParts

/-!
# The ratio of Frobenius distortion to mean strain
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Rigidity ExteriorBounds Stability
variable {H : Hole Standard.Λ (Fin 1) (Fin 25)} {R : ℝ}

theorem distortion_formula (S : Strain P) :
    distortion P ^ 2 = S.μ^2 * (24 + specPow S.δ 2) := by
  rw [distortion_sq,← S.diag.frob]
  have he (i) : (eigen S.μ S.δ i - 1)^2 =
      S.μ^2 * (1 + 2*S.δ i + S.δ i ^ 2) := by unfold eigen; ring
  simp only [he,← mul_sum,sum_add_distrib,S.sum_zero,sum_const,card_univ,
    nsmul_eq_mul,show Fintype.card Ax = 24 from Fintype.card_fin _,specPow]
  push_cast
  ring

theorem top_bound (S : Strain P) (hi : ∀ j, S.δ j ≤ S.δ i) :
    0 ≤ S.δ i ∧ 24 + specPow S.δ 2 ≤ 106 + 34.6*S.δ i := by
  have hk : 0 ≤ S.δ i := by
    have he := sum_le_sum (s := univ) (fun j _ => hi j)
    rw [S.sum_zero,sum_const,card_univ,nsmul_eq_mul,
      show Fintype.card Ax = 24 from Fintype.card_fin _] at he
    push_cast at he
    linarith only [he]
  have hp : posPower S.δ 2 ≤ 34.6*S.δ i := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (S.bounded.mass S.sum_zero) hk)
    rw [posMass,sum_mul]
    exact sum_le_sum fun j _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (max_le (hi j) hk) (pos_nn _)
  refine ⟨hk,?_⟩
  rw [spec_split _ 2 (by decide)]
  linarith only [hp,(S.bounded.negative_bounds S.sum_zero).1]

theorem below_sq {x y : ℝ} (h : 0 ≤ y) (hh : x^2 < y^2) : x < y :=
  lt_of_not_ge fun he => hh.not_ge (pow_le_pow_left₀ h he 2)

theorem equation_F1_scale (S : Strain P) : distortion P < 36*S.μ := by
  have hh : 24 + specPow S.δ 2 < 36^2 := by
    have hs := S.bounded.variance S.sum_zero (fun i => (S.below i).le)
    unfold ceilingV pairSq varD at hs
    linarith only [hs]
  apply below_sq (mul_pos (by norm_num) S.pos).le
  rw [distortion_formula S,mul_pow,mul_comm ((36:ℝ)^2)]
  exact mul_lt_mul_of_pos_left hh (pow_pos S.pos _)

end
end Leech24.Simplex
