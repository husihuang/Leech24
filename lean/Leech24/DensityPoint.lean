import Leech24.DensityRow

/-!
# The pointwise density bound, including the infinite ray
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame

variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

namespace Plan
variable {p : Plan}

open Cert Laguerre Intermediate Extraction
variable {A : PairData} {w : ℕ} {ls rs : List ℚ} {R : ℚ}

theorem Row.point (h : p.Row A R) (hx : 4 ≤ x)
    (he : x-8 ≤ -(p.gap:ℝ) ∨ p.gap ≤ x-8) :
    phi A.primal x + p.cost x ≤ 0 := by
  rw [h.pair.toValid.phi]
  have hg : 0 < (p.gap:ℝ) := by exact_mod_cast h.gap
  rcases le_or_gt 10 x with hh|hh
  · have hs := h.pair.upper x (by simpa using hh)
    rw [at_ten h.valid hh,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by simpa using hs) (Real.exp_pos _).le
  rcases he with hl|hr
  · have hs := h.left (8-x) (by linarith) (by linarith)
    have ha : axis true (8-x) = x := by simp [axis]
    rw [Band.Formula,← p.side_eq (by linarith) (by rw [ha]; linarith),ha] at hs
    exact hs
  have hs := h.right (x-8) hr (by linarith)
  have ha : axis false (x-8) = x := by simp [axis]
  rw [Band.Formula,← p.side_eq (by linarith) (by rw [ha]; linarith),ha] at hs
  exact hs

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem Row.aggregate (h : p.Row A R) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (hg : Switch.Gap L p.gap) :
    (∑' v : L, phi A.primal (q v.val)) + (p.k:ℝ)*33554430 ≤ A.P 0 := by
  obtain ⟨y,hy,hys⟩ := total h.valid hm hc hg
  have hs : Summable (fun v : L => phi A.primal (q v.val)) := by
    simpa using phi_sum L A.primal one_pos
  have ht : HasSum (fun v : L => if v = 0 then A.P 0 else 0) (A.P 0) := hasSum_ite_eq _ _
  apply le_trans (add_le_add le_rfl hy)
  apply hasSum_le _ (hs.hasSum.add hys) ht
  intro v
  split
  next h₀ => subst v; simp [at_zero h.valid,h.pair.toValid.left0]
  next h₀ =>
    exact h.point (hm _ v.property (fun he => h₀ (Subtype.ext he))) (hg _ v.property)

theorem Row.density (h : p.Row A R) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (hg : Switch.Gap L p.gap) :
    rho L < (R:ℝ) := by
  have hs : 0 < A.dual.eval 0 := by rw [h.pair.toValid.right0]; exact h.positive
  have hi := A.paired.density L hm hc
    (fun x hx => h.pair.lower x (by norm_num at hx ⊢; exact hx)) hs.le
  rw [h.pair.toValid.right0] at hi
  apply lt_of_mul_lt_mul_right _ h.positive.le
  linarith only [h.aggregate hm hc hg,hi,h.limit]

end Plan

end
end Leech24.Radial
