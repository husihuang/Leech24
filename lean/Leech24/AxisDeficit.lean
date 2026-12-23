import Leech24.FrameOutside
import Leech24.TraceIsometry

/-!
# A distinguished axis and bounds for all the other axes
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

def changeQ (T : Space ≃L[ℝ] Space) (b : OrthonormalBasis Ax ℝ Space) (i : Ax) :=
  q (T (b i)) - 1

theorem Strain.change_sum (S : Strain T) (b : OrthonormalBasis Ax ℝ Space) :
    ∑ i, changeQ T b i = 24*S.μ :=
  (trace_in_basis T.toLinearMap b).trans S.trace

theorem PackingMap.pair (h : PackingMap T) (he : SameClass Standard.Λ x y)
    (hne : x ≠ y) : 16 ≤ q (T x - T y) := by
  obtain ⟨z,hz,hg⟩ := he
  have hn : z ≠ 0 := by
    intro hj
    rw [hj,zero_add] at hg
    exact hne (sub_eq_zero.mp hg)
  rw [← map_sub,hg,map_add,q_double]
  linarith [h z hz hn]

theorem EightBasis.cross (h : EightBasis w b) (hm : PackingMap T) (hij : i ≠ j) :
    2*|⟪T (b i),T (b j)⟫| ≤ changeQ T b i + changeQ T b j := by
  have he := (h.source i).2.symm.trans (h.source j).2
  have ht : ⟪sqrt 8 • b i,sqrt 8 • b j⟫ = 0 := by
    rw [real_inner_smul_left,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,
      if_neg hij,mul_zero,mul_zero]
  have hn : q (sqrt 8 • b i) = 8 := by
    rw [q_smul,Real.sq_sqrt (by norm_num),q,b.norm_eq_one]; norm_num
  have hp := hm.pair he (by
    intro hi; rw [← hi,real_inner_self_eq_norm_sq,← q,hn] at ht; norm_num at ht)
  have hq := hm.pair (he.neg (h.source j).1) (by
    intro hi; rw [← neg_eq_iff_eq_neg.mpr hi,inner_neg_right,
      real_inner_self_eq_norm_sq,← q,hn] at ht; norm_num at ht)
  rw [map_smul,map_smul,← smul_sub,q_smul,Real.sq_sqrt (by norm_num),q_sub] at hp
  rw [map_neg,sub_neg_eq_add,map_smul,map_smul,← smul_add,q_smul,Real.sq_sqrt (by norm_num),
    q_add] at hq
  unfold changeQ
  rcases le_total 0 ⟪T (b i),T (b j)⟫ with ha|ha
  · rw [abs_of_nonneg ha]; linarith
  rw [abs_of_nonpos ha]; linarith

structure Deficit (t : Ax → ℝ) (i : Ax) (σ : ℝ) : Prop where
  nn : 0 ≤ σ
  first : t i = -σ
  others : ∀ j, i ≠ j → σ ≤ t j

theorem EightBasis.deficit (h : EightBasis w b) (S : Strain T)
    (hu : S.μ < 1/40) (hc : DeformedCover T) :
    ∃ i σ, Deficit (changeQ T b) i σ := by
  obtain ⟨i,hi⟩ := h.local_cover S hu hc (p := 0) (by norm_num)
  have he : changeQ T b i ≤ 0 := by
    simp only [sub_zero,q_neg,or_self] at hi
    exact sub_nonpos.mpr hi
  refine ⟨i,-changeQ T b i,neg_nonneg.mpr he,by rw [neg_neg],?_⟩
  intro j hij
  linarith only [h.cross S.pack hij,abs_nonneg ⟪T (b i),T (b j)⟫]

end
end Leech24.Rigidity
