import Leech24.SimplexCenter
import Leech24.AlignedQuadratic
import Leech24.SlopeSpectrum

/-!
# Choosing the marked direction next to a top eigenvector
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

def slope (K : ℝ) := 2 + c₀*((K-3.3)/2)

theorem lambda_strain (S : Strain P) : lambda P = 1 + S.μ := by
  rw [lambda,S.trace]; ring

theorem oriented_quad (S : Strain P) (g : Aut) :
    orientation P g = S.μ * sample (quad S.basis S.δ) g := by
  have he (i : Fin 25) :
      q (P (g.val (Y i))) - 2*lambda P = S.μ * quad S.basis S.δ (g.val (Y i)) := by
    rw [S.evaluated,iso_q,Yq,lambda_strain S]
    ring
  simp only [orientation_eq,he,sample,mean,← mul_sum,mul_div_assoc]

theorem possible (S : Strain P) (i : Ax) :
    ∃ g, S.μ*(c₀*((S.δ i-3.3)/2)) ≤ orientation P g := by
  obtain ⟨w,a,ha,j,hj⟩ := S.axis_lower i
  have hq : q (a j) = 1 := by simp [q,a.norm_eq_one]
  have hh : (S.δ i-3.3)/2 ≤ quad S.basis S.δ (a j) := by
    rw [changeQ,S.evaluated,hq] at hj
    apply le_of_mul_le_mul_left _ S.pos
    linarith only [hj]
  obtain ⟨g,hg⟩ := choose_line S.basis S.sum_zero (ha.source j).1 hq
  refine ⟨g,?_⟩
  rw [oriented_quad S]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hh (by norm_num [c₀])).trans hg) S.pos.le

theorem slope_estimate (S : Strain P) (hs : LocalRange P)
    (hc : CoversSq (P '' (Standard.Λ : Set Space)) R) (i : Ax) :
    2 + S.μ*slope (S.δ i) ≤ R := by
  obtain ⟨g,hg⟩ := possible S i
  have he := covering_bound hs hc g
  rw [lambda_strain S] at he
  unfold slope
  linarith only [he,hg]

end
end Leech24.Simplex
