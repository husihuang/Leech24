import Leech24.IntrusionDirections
import Leech24.BoostDet

/-!
# The two-axis perturbation for the density bound in Appendix F.8.3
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

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}
variable {D : Directions H x}

def change (B : ℝ) (z w : Space) : Tensor :=
  ((0.001:ℝ) • identTensor - (0.001:ℝ) • momentVec z) -
    (-2*B/25) • momentVec w

structure TwoAxis (P : Space ≃L[ℝ] Space) (D : Directions H x) (B : ℝ) : Prop where
  pos : 0 < B
  cap : B ≤ 3/50
  error : err P.toLinearMap = change B D.z D.w

omit [NeZero r] [NeZero n] in
theorem two_axis (D : Directions H x) (hp : 0 < B) (hu : B ≤ 3/50) :
    ∃ P, TwoAxis P D B := by
  have he : Sym (change B D.z D.w) :=
    ((sym_ident.mul _).sub ((sym_point D.z).mul _)).sub ((sym_point D.w).mul _)
  have hh : ‖change B D.z D.w‖ < 1 := by
    unfold change
    apply lt_of_le_of_lt (norm_sub_le _ _)
    apply lt_of_le_of_lt (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.001),
      Real.norm_eq_abs,abs_of_neg (by linarith only [hp] : -2*B/25 < 0),
      point_norm,point_norm,D.qw,D.qz]
    linarith only [hu,unit_tensor_bound]
  obtain ⟨P,hP⟩ := realize_error he hh
  exact ⟨P,hp,hu,hP⟩

namespace TwoAxis

variable (h : TwoAxis P D B)
include h
omit [NeZero n] [NeZero r]

theorem eval (y : Space) :
    q (P y) = 1.001*q y - 0.001*⟪D.z,y⟫^2 + (2*B/25)*⟪D.w,y⟫^2 := by
  have hh := moment_error P.toLinearMap y
  rw [h.error,change,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,tensor_sq,tensor_sq,real_inner_comm (momentVec y),Frame.moment_trace,
    Frame.dev] at hh
  change _ = q (P y) - q y at hh
  linarith only [hh]

theorem pair (y z : Space) :
    ⟪P y,P z⟫ = 1.001*⟪y,z⟫ + (-0.001)*⟪D.z,y⟫*⟪D.z,z⟫ + (2*B/25)*⟪D.w,y⟫*⟪D.w,z⟫ := by
  have he := h.eval (y+z)
  rw [map_add,q_add,q_add,inner_add_right,inner_add_right,h.eval,h.eval] at he
  linarith only [he]

theorem lower (y : Space) : 0.999*q y ≤ q (P y) := by
  have hh := inner_sq_le D.z y
  rw [D.qz] at hh
  rw [h.eval]
  linarith only [hh,mul_nonneg h.pos.le (sq_nonneg ⟪D.w,y⟫)]

theorem trace : traceH P.toLinearMap = 0.022 + 28*B/5 := by
  rw [← err_trace,h.error,change,inner_sub_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,ident_norm,Frame.moment_trace,Frame.moment_trace,
    D.qz,D.qw]
  ring

theorem det : LinearMap.det P.toLinearMap ^ 2 =
    0.999 * 1.001^22 * (1.001+28*B/5) := by
  rw [double_det (by norm_num) ((real_inner_comm _ _).trans D.wz) h.pair,D.qz,D.qw]
  ring

theorem density : detSmall P := by
  rw [detSmall,h.det]
  linarith only [h.cap]

end TwoAxis

end
end Leech24.Intrusion
