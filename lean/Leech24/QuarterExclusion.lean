import Leech24.QuarterProjection

/-!
# A uniform extra displacement of one hundred-thousandth in squared norm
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
open Cycles
variable {S : Strain T} {c : ℝ}

theorem projected_square (a p v : Space) (he : ⟪p,v⟫ = 0) :
    5*q a + 0.198*|⟪a,v⟫| ≤ 6*q (a-p) + 30*q p + 0.099^2*q v := by
  have hl := q_nonneg (a - (6:ℝ) • p - (0.099:ℝ) • v)
  have hr := q_nonneg (a - (6:ℝ) • p + (0.099:ℝ) • v)
  rw [q_sub,q_sub,q_smul,q_smul,real_inner_smul_right,real_inner_smul_right,
    inner_sub_left,real_inner_smul_left,he] at hl
  rw [q_add,q_sub,q_smul,q_smul,real_inner_smul_right,real_inner_smul_right,
    inner_sub_left,real_inner_smul_left,he] at hr
  rw [q_sub]
  rcases le_total 0 ⟪a,v⟫ with hv|hv
  · rw [abs_of_nonneg hv]; linarith only [hl]
  rw [abs_of_nonpos hv]; linarith only [hr]

theorem QuarterLine.excluded (hy : QuarterLine w y) (h : EightBasis w b)
    (S : Strain T) (hd : Lowest (changeQ T b) i σ)
    (hu : S.μ ≤ 1/20) (hc : c ≤ 0.00025) (hs : 0 ≤ σ+c)
    (hp : q p ≤ σ+c+0.00001) (he : ⟪p,T (b i)⟫ = 0) :
    1+c < q (T y - p) := by
  have ht := hd.first
  unfold changeQ at ht
  linarith only [projected_square (T y) p _ he,ht,hy.projection h S hd,hy.image h S hd,
    hu,hc,hs,hp]

theorem EightBasis.twelve_or_large (h : EightBasis w b) (hy : y ∈ paritySet Standard.Λ w)
    (hq : 8 < q y) : q y = 12 ∨ 16 ≤ q y := by
  obtain ⟨z,hz,he⟩ := hy.2.symm
  obtain ⟨k,hk⟩ := standard_even z hz
  obtain ⟨m,hm⟩ := standard_even.self_dual_subset h.mem _ hz
  have hg : q y = 8 + 4*((m:ℝ)+2*k) := by
    rw [show y = w+(z+z) by rw [← he]; abel,q_add,h.norm,inner_add_right,hm,q_double,hk]
    ring
  have hi : (0:ℤ) < m + 2*k := by exact_mod_cast (show (0:ℝ) < m+2*(k:ℝ) by linarith)
  by_cases hh : m + 2*k = 1
  · left
    have ht : (m:ℝ) + 2*k = 1 := by exact_mod_cast hh
    linarith
  right
  have ht : (2:ℝ) ≤ (m:ℝ) + 2*k := by exact_mod_cast (show 2 ≤ m+2*k by omega)
  linarith

theorem large_excluded (hy : 16 ≤ q y) (S : Strain T) (hu : S.μ ≤ 1/20)
    (hc : c ≤ 0.00025) (hp : q p ≤ 0.056) :
    8*(1+c) < q (T y - sqrt 8 • p) := by
  have hq := (mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-2.3*S.μ by linarith)).trans
    (S.uniform_lower _)
  have hh := q_nonneg (T y - (5:ℝ) • (sqrt 8 • p))
  rw [q_sub,real_inner_smul_right,q_smul,q_smul,Real.sq_sqrt (by norm_num)] at hh
  rw [q_sub,q_smul,Real.sq_sqrt (by norm_num)]
  linarith only [hh,hu,hq,hc,hp]

end
end Leech24.Rigidity
