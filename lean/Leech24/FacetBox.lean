import Leech24.CornerSupport

/-!
# The simultaneous slab inequalities control the full Euclidean norm
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}
variable {b : Ax → Space}

def Box (f : Ax → Space) (t : Ax → ℝ) (s : ℝ) :=
  {y : Space | ∀ i, 2*|⟪y,f i⟫| ≤ t i+s}

theorem Selected.control (h : Selected L w s b)
    (hy : y ∈ Box (φ w ∘ b) (tilt w ∘ b) s)
    (hx : x ∈ visible L w) : 2*⟪y,φ w x⟫ ≤ tilt w x+s := by
  obtain ⟨i,hi|hi⟩ := h.all x hx
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans (hy i)
  rw [hi,φ_neg,inner_neg_right,show tilt w (w-b i) = tilt w (b i) by
      rw [tilt,φ_neg,q_neg]; rfl]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two).trans (hy i)

theorem Selected.bounds [DiscreteTopology L] (h : Selected L w s b)
    (hy : y ∈ Box (φ w ∘ b) (tilt w ∘ b) s) : q y ≤ s := by
  obtain ⟨p,hp,hm⟩ := max_at_vertex h.gap.covers h.gap.face_has y
  have ht := hy 0
  rw [Function.comp_apply,Function.comp_apply,h.start,h.gap.negative] at ht
  have he : ⟪y-φ w p,φ w w⟫ = 0 := by
    have hw := φ_sign h.gap.len hp.1 (face_active h.gap.mem hp.1)
    rw [h.gap.negative] at hw
    rw [inner_sub_left]
    linarith only [ht,hw,le_abs_self ⟪y,φ w w⟫,neg_le_abs ⟪y,φ w w⟫]
  have hi (x : Space) (hx : x ∈ active L p) : ⟪y-φ w p,x⟫ ≤ 0 := by
    by_cases hn : x = 0
    · simp [hn]
    apply (φ_feasible (x := x) he ?_).2
    rw [inner_sub_left]
    linarith only [h.control hy ⟨hn,p,hp,hx⟩,φ_sign h.gap.len hp.1 hx]
  have ha := corner_support h.gap.covers hp.1 hm (φ_feasible he he.le).1 hi
  rw [inner_sub_right,real_inner_self_eq_norm_sq,← q] at ha
  linarith only [ha,q_sub y (φ w p),q_nonneg (y-φ w p),h.gap.center hp.1]

end
end Leech24.Extraction
