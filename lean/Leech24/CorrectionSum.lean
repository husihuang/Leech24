import Leech24.RadialWeights

/-!
# Summing the correction in equation (10)
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame

variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

namespace Plan
variable {p : Plan}

theorem at_zero (h : p.Valid) : p.cost 0 = 0 := by
  have hi := h.length
  have hz := zero_far (l := p.weights) (i := 1) (by omega) (show 2 ≤ (8:ℝ) by norm_num)
  simp [cost,weight,transfer,Switch.Coeff.radial,hz]

theorem at_ten (h : p.Valid) (hx : 10 ≤ x) : p.cost x = 0 := by
  have hi := h.length
  have hz := zero_far (l := p.weights) (i := 1) (by omega) (show 2 ≤ |x-8| by
    linarith [le_abs_self (x-8)])
  have hu : (p.gap:ℝ) ≤ 2/25 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.upper
  simp [cost,weight,transfer,Switch.Coeff.radial,hz,
    show x ≠ 0 by linarith,show ¬x < 8 by linarith,show x ≠ 8 by linarith,
    show ¬x < 8+5*(p.gap:ℝ) by linarith]

theorem at_eight (h : p.gap = 0) :
    p.cost 8 = (p.side true 0 + 23*p.side false 0)/24 := by
  norm_num [cost,weight,transfer,h,side,Transfer.eval,height,axis,Window.diff,Window.h,Window.dev]
  ring

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
theorem transfer_sum (h : p.Valid) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (hg : Switch.Gap L p.gap) :
    ∃ y : ℝ, 0 ≤ y ∧ HasSum (fun v : L => p.transfer (q v.val)) y := by
  rcases h.nonneg.eq_or_lt with he|hp
  · refine ⟨0,le_rfl,?_⟩
    simp only [transfer,if_pos he.symm]
    exact hasSum_zero
  simp only [transfer,if_neg hp.ne']
  exact Switch.equation8 (by simp [Space,Ax]) hm hc (by exact_mod_cast hp)
    (by norm_num; simpa using (Rat.cast_le (K := ℝ)).mpr h.upper) hg (h.admissible hp)

theorem total (h : p.Valid) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (hg : Switch.Gap L p.gap) :
    ∃ z : ℝ, p.k*33554430 ≤ z ∧ HasSum (fun v : L => p.cost (q v.val)) z := by
  obtain ⟨y,hy,hys⟩ := transfer_sum h hm hc hg
  obtain ⟨x,hx,hxs⟩ := windows_sum hm hc (i := 1) (l := p.weights)
    (by have := h.length; omega) h.positive
  have hw := (full_weight (by simp [Space,Ax]) hm hc).mul_left (p.k:ℝ)
  exact ⟨(p.k:ℝ)*33554430 + y - x,by linarith only [hy,hx],(hw.add hys).sub hxs⟩

end Plan

end
end Leech24.Radial
