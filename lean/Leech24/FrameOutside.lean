import Leech24.EightBasis
import Leech24.TraceCuts

/-!
# Uniform exclusion of the exterior of a norm-eight frame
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

def DeformedCover (T : Space ≃L[ℝ] Space) := CoversSq (T '' (Standard.Λ : Set Space)) 2

theorem DeformedCover.near (hc : DeformedCover T) (hw : w ∈ Standard.Λ) (x : Space) :
    ∃ y ∈ paritySet Standard.Λ w, q (T y - x) ≤ 8 := by
  obtain ⟨_,⟨z,hz,rfl⟩,hd⟩ := hc ((1/2:ℝ) • (T w - x))
  refine ⟨w - (z+z),⟨Standard.Λ.sub_mem hw (Standard.Λ.add_mem hz hz),z,hz,by abel⟩,?_⟩
  rw [map_sub,map_add,show T w - (T z+T z) - x =
    (2:ℝ) • ((1/2:ℝ) • (T w - x) - T z) by module,q_smul]
  linarith

theorem EightBasis.next (h : EightBasis w b) (hy : y ∈ paritySet Standard.Λ w)
    (hq : 8 < q y) : 12 ≤ q y := by
  obtain ⟨z,hz,he⟩ := hy.2.symm
  obtain ⟨k,hk⟩ := standard_even z hz
  obtain ⟨m,hm⟩ := standard_even.self_dual_subset h.mem _ hz
  have hg : q y = 8 + 4*((m:ℝ)+2*k) := by
    rw [show y = w+(z+z) by rw [← he]; abel,q_add,h.norm,inner_add_right,hm,q_double,hk]
    ring
  have hi : (0:ℤ) < m + 2*k := by exact_mod_cast (show (0:ℝ) < m+2*(k:ℝ) by linarith)
  have hu : (1:ℝ) ≤ (m:ℝ) + 2*k := by exact_mod_cast (show 1 ≤ m + 2*k by omega)
  linarith

theorem exterior_test (hp : q p ≤ 0.18^2)
    (hd : q (u - sqrt 8 • p) ≤ 8) : q u < 0.9425*12 := by
  have hh := q_nonneg ((0.18:ℝ) • (u - sqrt 8 • p) - sqrt 8 • p)
  rw [q_sub,q_smul,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,← q,
    q_smul,Real.sq_sqrt (by norm_num)] at hh
  rw [q_sub,q_smul,Real.sq_sqrt (by norm_num)] at hd hh
  linarith

theorem EightBasis.local_cover (h : EightBasis w b) (S : Strain T)
    (hu : S.μ < 1/40) (hc : DeformedCover T) (hp : q p ≤ 0.18^2) :
    ∃ i, q (T (b i) - p) ≤ 1 ∨ q (-T (b i) - p) ≤ 1 := by
  obtain ⟨y,hy,hd⟩ := hc.near h.mem (sqrt 8 • p)
  have hq : q y ≤ 8 := by
    by_contra! hq
    have he := mul_le_mul_of_nonneg_left (h.next hy hq)
      (show 0 ≤ 1-2.3*S.μ by linarith)
    linarith only [hu,he,S.uniform_lower y,exterior_test hp hd]
  obtain ⟨i,hi|hi⟩ := h.axes y ⟨hy,hq⟩
  · rw [hi,map_smul,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)] at hd
    exact ⟨i,Or.inl (by linarith)⟩
  rw [hi,map_neg,map_smul,← smul_neg,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)] at hd
  exact ⟨i,Or.inr (by linarith)⟩

end
end Leech24.Rigidity
