import Leech24.EdgeTable

/-!
# Strict signs before taking powers in the edge weights, (H3)
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Bernstein
variable {x : ℝ}

theorem difference_pos (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 < polyV x (edgeL x) - scale x*0.056 ∧
    0 < scale x*(1.06*edgeU x) - polyV x (edgeL x) := by
  rcases le_total x (1/12) with hl | hl
  · have he : edgeL x = 0 := by rw [edgeL,max_eq_left (by linarith)]; norm_num
    let t := 12*x
    have ht : 0 ≤ t := by unfold t; positivity
    have ht' : t ≤ 1 := by unfold t; linarith
    have a₁ := Plo_poly t
    have a₂ := Qlo_poly t
    rw [show t/12 = x by unfold t; ring] at a₁ a₂
    rw [he,a₁,a₂]
    exact ⟨Plo_pos ht ht',Qlo_pos ht ht'⟩
  · have he : edgeL x = (x-1/12)^2 := by rw [edgeL,max_eq_right (by linarith)]
    let t := (12*x-1)/11
    have ht : 0 ≤ t := by unfold t; linarith
    have ht' : t ≤ 1 := by unfold t; linarith
    have a₁ := Phi_poly t
    have a₂ := Qhi_poly t
    rw [show (1+11*t)/12 = x by unfold t; ring] at a₁ a₂
    rw [he,a₁,a₂]
    exact ⟨Phi_pos ht ht',Qhi_pos ht ht'⟩

theorem signs_H3 (hx : 0 ≤ x) (hu : x ≤ 1) :
    0.056 ≤ edgeU x ∧ 0.056 < edgeV x ∧ edgeV x < 1.06*edgeU x := by
  obtain ⟨h₁,h₂⟩ := difference_pos hx hu
  rw [← scale_V hx] at h₁ h₂
  refine ⟨?_,lt_of_mul_lt_mul_left (sub_pos.mp h₁) (scale_pos hx).le,
    lt_of_mul_lt_mul_left (sub_pos.mp h₂) (scale_pos hx).le⟩
  rw [edgeU_linear]
  unfold u₀ m a
  linarith

end Bernstein

theorem Diagram.signs (P : Diagram) (i j : Node) :
    0.056 ≤ P.U i j ∧ 0.056 < P.V i j ∧ P.V i j < 1.06*P.U i j :=
  Bernstein.signs_H3 (P.nonneg i j) (P.x_le i j)

end
end Leech24.Angle
