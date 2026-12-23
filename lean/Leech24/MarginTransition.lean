import Leech24.Reconstruction
import Leech24.ShellSpan
import Leech24.SimplexSlope
import Leech24.MarginRanges

/-!
# The global transition once a small-trace presentation is known
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

open ExteriorBounds Simplex

def Presented (L : Submodule ℤ Space) :=
  ∃ P, Carries P L ∧ traceH P.toLinearMap < 0.735 ∧ detSmall P

def nearRange (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :=
  coveringRadius L^2 ≤ 2 + 1/1000000

theorem presented_of_trace (hp : Carries P L) (ht : traceH P.toLinearMap < 0.735)
    (hr : 0.85 < rho L) : Presented L :=
  ⟨P,hp,ht,small_det hp hr⟩

theorem transition (hm : MinSq (L : Set Space) 4) (hc : nearRange L) (h : Presented L) :
    Isometric L ∨ 2 + delta L / 12 < coveringRadius L ^ 2 := by
  obtain ⟨P,hp,ht,he⟩ := h
  have hq := carries_min hp hm
  rcases trace_alternative hq with ho|hs
  · left
    apply delta_zero.mp
    exact le_antisymm ((delta_le hp).trans_eq ((distortion_zero P).mpr ho)) (delta_nonneg L)
  obtain ⟨S⟩ := strain_exists hq hs
  have hb : CoversSq (P '' (Standard.Λ : Set Space)) (coveringRadius L ^ 2) := by
    rw [carries_image hp]; exact covering_sq_le.mp le_rfl
  have hf := (S.reduced_F1 ht he hb).2
  have hn : distortion P ≠ 0 :=
    fun hz => hs.ne' ((trace_zero_iff hq).mpr ((distortion_zero P).mp hz))
  have hl : anisotropy P ≤ lambda P / 175 := by
    unfold nearRange at hc
    rw [lambda]
    linarith only [anisotropy_le P,hf,hc,hs]
  right
  linarith only [delta_le hp,eq_F6 hq hn hl hb]

def target (L : Submodule ℤ Space) : ℝ := 2 + min (1/1000000) (delta L/12)

theorem isometric_eq (hi : Isometric L) : coveringRadius L ^ 2 = target L := by
  rw [target,delta_zero.mpr hi,(isometric_radii hi).2,Real.sq_sqrt (by norm_num)]
  norm_num

theorem gap_from_presentation (hm : MinSq (L : Set Space) 4) (h : nearRange L → Presented L)
    (hn : ¬ Isometric L) :
    target L < coveringRadius L ^ 2 := by
  by_cases hc : nearRange L
  · exact lt_of_le_of_lt
      (add_le_add_left (min_le_right _ _) _) ((transition hm hc (h hc)).resolve_left hn)
  unfold nearRange at hc
  exact lt_of_le_of_lt (add_le_add_left (min_le_left _ _) _) (lt_of_not_ge hc)

theorem near_delta (hm : MinSq (L : Set Space) 4) (hc : nearRange L) (h : Presented L) :
    delta L ≤ 12*(coveringRadius L ^ 2 - 2) ∧ 12*(coveringRadius L ^ 2 - 2) ≤ 0.000012 := by
  refine ⟨?_,by unfold nearRange at hc; linarith only [hc]⟩
  rcases transition hm hc h with hi|he
  · rw [delta_zero.mpr hi,(isometric_radii hi).2,Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [he]

end
end Leech24.Stability
