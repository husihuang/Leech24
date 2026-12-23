import Leech24.MarginBudget

/-!
# Relaxed bounds on axis stretch and the lower bound on J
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

theorem Flex.table (h : Flex t σ (0.005*μ)) (hd : Lowest t i σ)
    (he : ∑ k, t k = 24*μ) (hp : 0 < μ) (hu : μ ≤ 1/20)
    (hs : 0 ≤ σ+0.005*μ) (j : Ax) :
    t j ≤ 0.216+0.06*μ ∧ t j ≤ 0.092+5.66*μ ∧ t j ≤ 0.247-1.02*μ := by
  by_cases hij : i = j
  · subst j; rw [hd.first]; constructor
    · linarith only [hp,hs]
    constructor <;> linarith only [hp,hu,hs]
  have ha := hd.spare he hp j
  have h1 := h.test hd he hij 0.192 0.0415
  have h2 := h.test hd he hij 0.164 0.020
  have h3 := h.test hd he hij 0.195 0.0452
  unfold gain at h1 h2 h3
  exact ⟨by linarith only [hp,hu,h1,ha],by linarith only [hp,hu,h2,ha],
    by linarith only [hp,hu,h3,ha]⟩

theorem of_margin (h : MarginCover S 0.01) : Mild S (0.005*S.μ) := by
  rw [Mild,show 2*(0.005*S.μ) = 0.01*S.μ by ring]
  exact h

theorem EightBasis.flexible (h : EightBasis w b) (S : Strain T)
    (hu : S.μ ≤ 1/20) (hc : MarginCover S 0.01) :
    22.88 ≤ S.J ∧ ∀ j, changeQ T b j ≤ 0.216+0.06*S.μ ∧
      changeQ T b j ≤ 0.092+5.66*S.μ ∧ changeQ T b j ≤ 0.247-1.02*S.μ := by
  obtain ⟨i,σ,hd⟩ := h.lowest S
  have hp : 0.005*S.μ ≤ 0.00025 := by linarith only [hu]
  have hs := (of_margin hc).short_axis h hu hp hd
  have hh := (of_margin hc).budget h hu hp hd
  refine ⟨?_,hh.table hd (S.change_sum b) S.pos hu hs⟩
  exact (le_div_iff₀ S.pos).mpr (hh.trace (S.change_sum b) S.pos hs)

theorem Strain.eq_F3 (S : Strain T) (hu : S.μ ≤ 1/20) (hc : MarginCover S 0.01) :
    22.88 ≤ S.J := by
  obtain ⟨w,b,h,_⟩ := S.axis_lower 0
  exact (h.flexible S hu hc).1

theorem Strain.flex_cap (S : Strain T) (hu : S.μ ≤ 1/20) (hc : MarginCover S 0.01)
    (i : Ax) : S.δ i ≤ 0.184*S.J + 12.62 := by
  obtain ⟨w,b,h,j,hj⟩ := S.axis_lower i
  have he := ((h.flexible S hu hc).2 j).2.1
  apply le_of_mul_le_mul_left _ S.pos
  linarith only [hj,S.inv_id,he]

theorem Strain.cut_margin (S : Strain T) (ht : traceH T.toLinearMap < 0.735)
    (he : detSmall T) (hc : MarginCover S 0.01) : 56 < S.J := by
  have hu := S.first_cut ht he
  by_contra! hh
  have hb (i : Ax) : S.δ i ≤ 23 :=
    by linarith only [hh,S.flex_cap (by linarith only [hu]) hc i]
  have hm := S.second_cut (by linarith) he hb
  linarith only [S.inv_id,mul_le_mul_of_nonneg_left hh S.pos.le,hm]

end
end Leech24.Rigidity
