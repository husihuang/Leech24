import Leech24.QuarterExclusion

/-!
# A uniform neighborhood where only the 24 frame lines can cover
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

theorem Mild.local_cover (hc : Mild S c) (h : EightBasis w b)
    (hu : S.μ ≤ 1/20) (hl : c ≤ 0.00025) (hd : Lowest (changeQ T b) i σ)
    (hp : q p ≤ σ+c+0.00001) (he : ⟪p,T (b i)⟫ = 0) :
    ∃ j, q (T (b j) - p) ≤ 1+c ∨ q (-T (b j) - p) ≤ 1+c := by
  obtain ⟨y,hy,hq⟩ := hc.near h.mem (sqrt 8 • p)
  have hs : q y ≤ 8 := by
    by_contra! hh
    rcases h.twelve_or_large hy hh with ht|ht
    · let v := (sqrt 8)⁻¹ • y
      have hv : sqrt 8 • v = y := smul_inv_smul₀ (by positivity) y
      have hx : QuarterLine w v := by
        refine ⟨by rw [hv]; exact hy,?_⟩
        rw [← hv,q_smul,Real.sq_sqrt (by norm_num)] at ht
        linarith only [ht]
      have hf := hx.excluded h S hd hu hl (hc.short_axis h hu hl hd) hp he
      rw [← hv,map_smul,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)] at hq
      linarith only [hf,hq]
    exact (large_excluded ht S hu hl
      (show q p ≤ 0.056 by linarith only [hd.total (S.change_sum b),hu,hl,hp])).not_ge hq
  obtain ⟨j,hj|hj⟩ := h.axes y ⟨hy,hs⟩
  · rw [hj,map_smul,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)] at hq
    exact ⟨j,Or.inl (by linarith)⟩
  rw [hj,map_neg,map_smul,← smul_neg,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)] at hq
  exact ⟨j,Or.inr (by linarith)⟩

theorem point_above (hp : σ < q p) (hn : 0 ≤ σ)  :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ σ < q (r • p) ∧ q (r • p) ≤ σ + 0.00001 := by
  obtain ⟨a,ha,hh⟩ := exists_between (lt_min hp (by linarith : σ < σ + 0.00001))
  have hm := hn.trans_lt ha
  have he := hn.trans_lt hp
  have hv := lt_min_iff.mp hh
  refine ⟨sqrt (a / q p),Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by simpa using (div_le_one he).mpr hv.1.le⟩
  rw [q_smul,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ he.ne']
  exact ⟨ha,hv.2.le⟩

def SignedMargin (t : Ax → ℝ) (σ c : ℝ) (f : Ax → Space) :=
  ∀ ε : Ax → ℝ, (∀ i, |ε i| = 1) →
    ∃ p : Space, q p ≤ σ+c ∧ ∀ i, 2*⟪f i,p⟫ = (t i+σ)*ε i

theorem Mild.control (hc : Mild S c) (h : EightBasis w b)
    (hu : S.μ ≤ 1/20) (hl : c ≤ 0.00025) (hd : Lowest (changeQ T b) i σ) :
    SignedMargin (changeQ T b) σ c (fun j => T (b j)) := by
  intro ε hε
  obtain ⟨p,hp⟩ := solve_dual T b (fun j => (changeQ T b j+σ)*ε j)
  refine ⟨p,?_,hp⟩
  by_contra! hq
  obtain ⟨r,hr,hr',ha,hb⟩ := point_above hq (hc.short_axis h hu hl hd)
  have ht : ⟪r • p,T (b i)⟫ = 0 := by
    have hi := hp i
    rw [hd.first,neg_add_cancel,zero_mul] at hi
    rw [real_inner_smul_left,real_inner_comm,
      show ⟪T (b i),p⟫ = 0 by linarith only [hi],mul_zero]
  obtain ⟨j,hj⟩ := hc.local_cover h hu hl hd hb ht
  have he : |2*⟪T (b j),r • p⟫| ≤ changeQ T b j+σ := by
    rw [real_inner_smul_right,mul_left_comm,hp,abs_mul,abs_of_nonneg hr,abs_mul,
      abs_of_nonneg (hd.ner j),hε,mul_one]
    exact mul_le_of_le_one_left (hd.ner j) hr'
  rw [abs_le,changeQ] at he
  rcases hj with hj|hj
  · rw [q_sub] at hj; linarith only [ha,hj,he.2]
  rw [q_sub,q_neg,inner_neg_left] at hj; linarith only [ha,hj,he.1]

end
end Leech24.Rigidity
