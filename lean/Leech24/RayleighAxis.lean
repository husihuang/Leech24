import Leech24.FrameOutside

/-!
# Finding a full frame close to each eigendirection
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

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}

theorem Strain.rayleigh (S : Strain T) (x : Space) (i : Ax) :
    (S.δ i+3.3) * ⟪x,S.basis i⟫^2 ≤ quad S.basis S.δ x + 3.3*q x := by
  rw [← quad_one S.basis x]
  unfold quad
  rw [Finset.mul_sum,← sum_add_distrib]
  have hh (k : Ax) : S.δ k * ⟪x,S.basis k⟫^2 + 3.3*(1 * ⟪x,S.basis k⟫^2) =
      (S.δ k + 3.3) * ⟪x,S.basis k⟫^2 := by ring
  simp_rw [hh]
  exact single_le_sum (f := fun k => (S.δ k + 3.3) * ⟪x,S.basis k⟫^2)
    (fun k _ => mul_nonneg (by linarith [S.above k]) (sq_nonneg _)) (mem_univ i)

theorem axis_approx (hv : q v = 1) :
    ∃ w b, EightBasis w b ∧ ∃ j : Ax, 1/2 ≤ ⟪b j,v⟫^2 := by
  obtain ⟨w,hw,hq,hp⟩ := directions hv
  obtain ⟨b,hb⟩ := eight_basis hw hq
  obtain ⟨j,hj⟩ := hb.hit
  refine ⟨w,b,hb,j,?_⟩
  have he : 4 ≤ ⟪v,w⟫ ^ 2 := by nlinarith
  rw [real_inner_comm] at he
  rcases hj with hj|hj
  · rw [hj,real_inner_smul_left,mul_pow,Real.sq_sqrt (by norm_num)] at he
    linarith
  rw [hj,inner_neg_left,neg_sq,real_inner_smul_left,mul_pow,Real.sq_sqrt (by norm_num)] at he
  linarith

end
end Leech24.Rigidity
