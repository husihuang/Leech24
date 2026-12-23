import Leech24.DeficitBounds
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The signed displacement, valid at the covering boundary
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

theorem point_on_ray (hp : σ < q p) (hn : 0 ≤ σ) (hu : σ < 0.18^2) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ σ < q (r • p) ∧ q (r • p) ≤ 0.18^2 := by
  obtain ⟨a,ha,hh⟩ := exists_between (lt_min hp hu)
  have hm := hn.trans_lt ha
  have he := hn.trans_lt hp
  have hv := lt_min_iff.mp hh
  refine ⟨sqrt (a / q p),Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by simpa using (div_le_one he).mpr hv.1.le⟩
  rw [q_smul,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ he.ne']
  exact ⟨ha,hv.2.le⟩

theorem solve_dual (T : Space ≃L[ℝ] Space) (b : OrthonormalBasis Ax ℝ Space)
    (d : Ax → ℝ) : ∃ p : Space, ∀ i, 2*⟪T (b i),p⟫ = d i := by
  let a := ∑ i, (d i/2) • b i
  let f := (innerSL ℝ a).comp T.symm.toContinuousLinearMap
  obtain ⟨p,hp⟩ := (InnerProductSpace.toDual ℝ Space).surjective f
  refine ⟨p,fun i => ?_⟩
  have h : ⟪p,T (b i)⟫ = ⟪a,b i⟫ := by
    rw [← InnerProductSpace.toDual_apply,hp]
    change ⟪a,T.symm (T (b i))⟫ = _
    rw [T.symm_apply_apply]
  rw [real_inner_comm,h]
  simp [a,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]
  ring

def SignedControl (t : Ax → ℝ) (σ : ℝ) (f : Ax → Space) :=
  ∀ ε : Ax → ℝ, (∀ i, |ε i| = 1) →
    ∃ p : Space, q p ≤ σ ∧ ∀ i, 2*⟪f i,p⟫ = (t i+σ)*ε i

theorem EightBasis.signed (h : EightBasis w b) (S : Strain T)
    (hu : S.μ < 1/40) (hc : DeformedCover T)
    (hd : Deficit (changeQ T b) i σ) :
    SignedControl (changeQ T b) σ (fun j => T (b j)) := by
  intro ε hε
  obtain ⟨p,hp⟩ := solve_dual T b (fun j => (changeQ T b j+σ)*ε j)
  refine ⟨p,?_,hp⟩
  by_contra! hq
  obtain ⟨r,hl,hr,ha,hb⟩ := point_on_ray hq hd.nn (hd.small (S.change_sum b) hu)
  obtain ⟨j,hj⟩ := h.local_cover S hu hc hb
  have he : |2*⟪T (b j),r • p⟫| ≤ changeQ T b j+σ := by
    rw [real_inner_smul_right,mul_left_comm,hp,abs_mul,abs_of_nonneg hl,abs_mul,
      abs_of_nonneg (hd.ner j),hε,mul_one]
    exact mul_le_of_le_one_left (hd.ner j) hr
  rw [abs_le,changeQ] at he
  rcases hj with hj|hj
  · rw [q_sub] at hj; linarith
  rw [q_sub,q_neg,inner_neg_left] at hj; linarith

end
end Leech24.Rigidity
