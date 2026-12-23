import Leech24.FacetScale

/-!
# Uniform bounds for every active line, with no assumption of simplicity
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

structure Gap (L : Submodule ℤ Space) (w : Space) (s : ℝ) : Prop where
  min : MinSq (L : Set Space) 4
  covers : CoversSq (L : Set Space) 2
  mem : w ∈ L
  len : q w = 8*(1-s)
  pos : 0 < s
  small : s ≤ 1/100

namespace Gap

theorem ne (h : Gap L w s) : w ≠ 0 := by
  have ht := h.len
  intro he
  rw [he,q_zero] at ht
  linarith [h.small]

theorem face_has (h : Gap L w s) : (face L w).Nonempty :=
  ⟨_,face_midpoint h.min h.mem (by rw [h.len]; linarith [h.pos])⟩

theorem negative (h : Gap L w s) : tilt w w = -s := by
  rw [tilt,φ_end,h.len]; ring

theorem positive (h : Gap L w s) (hx : x ∈ L) (hn : x ≠ 0) (he : x ≠ w) :
    s ≤ tilt w x := by
  have ha := φ_pair h.min h.mem hx h.mem he (by simpa using hn)
  rw [h.negative] at ha
  linarith only [ha,abs_nonneg ⟪φ w x,φ w w⟫]

theorem center (h : Gap L w s) (hp : p ∈ face L w) : q (φ w p) ≤ s := by
  rw [φ_center hp,h.len]
  linarith [cell_bound h.covers hp.1]

theorem upper (h : Gap L w s) (hp : p ∈ face L w) (hx : x ∈ active L p) :
    tilt w x ≤ 21/100 := by
  have ha := inner_sq_le (φ w p) (φ w x)
  have hb := mul_le_mul_of_nonneg_right (h.center hp) (q_nonneg (φ w x))
  have hc := congrArg (fun a : ℝ => a^2) (φ_sign h.len hp hx)
  rw [φ_norm w x] at ha hb
  have hh : (tilt w x - s)^2 ≤ 4*s := by dsimp at hc; linarith only [ha,hb,hc]
  by_contra! ht
  nlinarith only [h.small,ht,hh]

theorem distinct (h : Gap L w s) (hp : p ∈ face L w)
    (hx : x ∈ active L p) (hy : y ∈ active L p) (hn : x ≠ 0) (ho : y ≠ 0) :
    x ≠ w-y := by
  intro he
  have he' : y ≠ w := by intro hy'; rw [hy',sub_self] at he; contradiction
  have ha := φ_sign h.len hp hx
  rw [he,φ_neg,inner_neg_right,show tilt w (w-y) = tilt w y by rw [tilt,φ_neg,q_neg]; rfl] at ha
  linarith only [ha,φ_sign h.len hp hy,h.positive hy.1 ho he',h.pos]

end Gap

end
end Leech24.Extraction
