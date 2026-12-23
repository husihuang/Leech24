import Leech24.ExtraColumn
import Leech24.VertexCount
import Leech24.Facet
import Mathlib.Tactic.Module

/-!
# Centering and rescaling all active points on a Voronoi face
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
open Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}

def φ (w x : Space) := (sqrt 2)⁻¹ • (x - (1/2:ℝ) • w)
def tilt (w x : Space) := q (φ w x) - 1

theorem φ_norm (w x : Space) : q (φ w x) = 1 + tilt w x := by
  unfold tilt; ring

theorem φ_sq (w x : Space) : q (φ w x) = q (x - (1/2:ℝ) • w)/2 := by
  rw [φ,q_smul,inv_pow,Real.sq_sqrt (by norm_num)]; ring

theorem φ_end (w : Space) : q (φ w w) = q w / 8 := by
  rw [φ_sq,show w - (1/2:ℝ) • w = (1/2:ℝ) • w by module,q_smul]
  ring

theorem φ_neg (w x : Space) : φ w (w-x) = -φ w x := by unfold φ; module

theorem φ_diff (w x y : Space) : q (φ w x - φ w y) = q (x-y)/2 := by
  rw [φ,φ,← smul_sub,sub_sub_sub_cancel_right,q_smul,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem φ_pair (hm : MinSq (L : Set Space) 4) (hw : w ∈ L) (hx : x ∈ L)
    (hy : y ∈ L) (he : x ≠ y) (ho : x ≠ w-y) :
    2 * |⟪φ w x,φ w y⟫| ≤ tilt w x + tilt w y := by
  have ha : 2 ≤ q (φ w x - φ w y) := by rw [φ_diff]; linarith [hm.pair hx hy he]
  have hb : 2 ≤ q (φ w x + φ w y) := by
    rw [← sub_neg_eq_add,← φ_neg,φ_diff]
    linarith [hm.pair hx (L.sub_mem hw hy) ho]
  rw [q_sub] at ha
  rw [q_add] at hb
  unfold tilt
  rcases le_total 0 ⟪φ w x,φ w y⟫ with ht|ht
  · rw [abs_of_nonneg ht]; linarith
  rw [abs_of_nonpos ht]; linarith

theorem φ_center (hp : p ∈ face L w) : q (φ w p) = q p/2 - q w/8 := by
  rw [φ_sq,q_sub,real_inner_smul_right,real_inner_comm w p,hp.2,q_smul]
  ring

theorem φ_sign (hw : q w = 8*(1-s)) (hp : p ∈ face L w) (hx : x ∈ active L p) :
    2 * ⟪φ w p,φ w x⟫ = tilt w x + s := by
  have he := φ_diff w p x
  rw [q_sub,φ_center hp,hw,q_sub_comm p x,(active_iff.mp hx).2] at he
  unfold tilt
  linarith

end
end Leech24.Extraction
