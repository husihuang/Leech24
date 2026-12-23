import Leech24.OneAxis

/-!
# Physical coordinates of the center and the distance to the chosen point
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

def shift (P : Space ≃L[ℝ] Space) (x : Space) (s : ℝ) := (tilt s/axial s) • P x

namespace OneAxis
variable (h : OneAxis P x s)
include h

theorem paired (y : Space) : ⟪P y,shift P x s⟫ = tilt s*⟪x,y⟫ := by
  rw [shift,real_inner_smul_right,real_inner_comm,h.axis]
  have := h.small.axial_pos
  field_simp

theorem pull_shift : pull P (shift P x s) = tilt s • x := by
  apply ext_inner_left ℝ
  intro y
  rw [pull_eq,h.paired,real_inner_smul_right,real_inner_comm]

theorem site :
    distanceSq P (shift P x s) x = targetSq s := by
  unfold distanceSq shift targetSq
  rw [← one_smul ℝ (P x),smul_smul,mul_one,← sub_smul,q_smul,h.self]
  have := h.small.axial_pos
  field_simp

theorem enters :
    distanceSq P (shift P x s) x < 2 := h.site.trans_lt h.small.target

theorem others (hy : 2 ≤ q y) (hne : 4 ≤ q (x-y)) :
    margin s ≤ distanceSq P (shift P x s) y - q (shift P x s) := by
  rw [q_sub,h.length,lengthSq] at hne
  have hp : ⟪x,y⟫ ≤ q y/2-1+mass s := by linarith only [hne]
  rw [distanceSq,q_sub,h.paired]
  rcases le_total (q y) 4 with hu|hu
  · have he := q_nonneg (x+y)
    rw [q_add,h.length] at he
    have hlo : -4 ≤ ⟪x,y⟫ := by linarith only [he,h.small.sq_range.2,hu]
    have hhi : ⟪x,y⟫ ≤ 4 := by linarith only [hp,h.small.mass_range.2,hu]
    rw [h.eval]
    exact (h.small.near_score hy hlo hhi hp).trans_eq (by unfold score; ring)
  have he := h.small.far_score (p := ⟪x,y⟫) hu
    (by linarith only [hp,hu,h.small.mass_range.2])
  linarith only [he,h.lower y]

end OneAxis

end
end Leech24.Intrusion
