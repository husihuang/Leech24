import Leech24.BottomSpectrum

/-!
# The exact and relaxed bounds (C10) and (F4)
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

variable {h : ℝ}

def stretchBound (J h c : ℝ) :=
  min 34.4 (h-1+c+min (0.432*J) (min (0.184*J+11.2) (0.494*J-2.16)))

theorem Bottom.eq_F4 (hm : Bottom S.δ h) (hu : S.μ ≤ 1/20)
    (hc : MarginCover S 0.01) (i : Ax) : S.δ i ≤ stretchBound S.J h 0.12 := by
  obtain ⟨w,b,hb,j,hj⟩ := hm.axis i
  obtain ⟨h₁,h₂,h₃⟩ := (hb.flexible S hu hc).2 j
  refine le_min (S.below i).le (sub_le_iff_le_add'.mp (le_min ?_ (le_min ?_ ?_))) <;>
    apply le_of_mul_le_mul_left _ S.pos <;> linarith only [hj,h₁,h₂,h₃,S.inv_id]

theorem Mild.exact_table (hc : Mild S 0) (hu : S.μ ≤ 1/20)
    (hb : EightBasis w b) (j : Ax) :
    23 ≤ S.J ∧ changeQ T b j ≤ 0.216 ∧ changeQ T b j ≤ 0.092+5.6*S.μ ∧
      changeQ T b j ≤ 0.247-1.08*S.μ := by
  obtain ⟨i,σ,hd⟩ := hb.lowest S
  have hs := hc.short_axis hb hu (by norm_num) hd
  have hh := hc.budget hb hu (by norm_num) hd
  have he := S.change_sum b
  have hp := S.pos
  have ht : 23*S.μ ≤ 1 := by
    have h1 := hh.constant he hp
    have h2 : 0 < σ := by
      by_contra! h
      have hz : σ = 0 := by linarith only [h,hs]
      rw [hz,add_zero,add_zero,zero_mul] at h1
      linarith only [h1,pow_pos hp 2]
    apply le_of_mul_le_mul_right _ h2
    linarith only [h1,sq_nonneg (S.μ-σ)]
  refine ⟨(le_div_iff₀ hp).mpr ht,?_⟩
  by_cases hij : i = j
  · subst j; rw [hd.first]; constructor
    · linarith only [hp,hs]
    constructor <;> linarith only [hp,hu,hs]
  have ha := hd.spare he hp j
  have h1 := hh.test hd he hij 0.192 0.0415
  have h2 := hh.test hd he hij 0.164 0.020
  have h3 := hh.test hd he hij 0.195 0.0452
  unfold gain at h1 h2 h3
  exact ⟨by linarith only [hp,ht,h1,ha],by linarith only [hp,ht,h2,ha],
    by linarith only [hp,ht,h3,ha]⟩

theorem Bottom.eq_C10 (hm : Bottom S.δ h) (hu : S.μ ≤ 1/20)
    (hc : Mild S 0) (i : Ax) : 23 ≤ S.J ∧ S.δ i ≤ stretchBound S.J h 0 := by
  obtain ⟨w,b,hb,j,hj⟩ := hm.axis i
  obtain ⟨he,h₁,h₂,h₃⟩ := hc.exact_table hu hb j
  refine ⟨he,le_min (S.below i).le (sub_le_iff_le_add'.mp (le_min ?_ (le_min ?_ ?_)))⟩ <;>
    apply le_of_mul_le_mul_left _ S.pos <;> linarith only [hj,h₁,h₂,h₃,S.inv_id]

end
end Leech24.Rigidity
