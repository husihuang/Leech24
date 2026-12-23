import Leech24.ShortMoment

/-!
# Orthogonal projection away from the scalar tensor
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

def removeTrace (V : Tensor) := V - (⟪V,identTensor⟫/24) • identTensor
def lambda (P : Space ≃L[ℝ] Space) := 1 + traceH P.toLinearMap/24
def traceless (P : Space ≃L[ℝ] Space) := traceFree P.toLinearMap
def anisotropy (P : Space ≃L[ℝ] Space) := ‖traceless P‖

theorem no_trace (V : Tensor) : ⟪removeTrace V,identTensor⟫ = 0 := by
  rw [removeTrace,inner_sub_left,real_inner_smul_left,ident_norm]
  ring

theorem remove_pair (h : ⟪W,identTensor⟫ = 0) (V : Tensor) : ⟪W,removeTrace V⟫ = ⟪W,V⟫ := by
  rw [removeTrace,inner_sub_right,real_inner_smul_right,h,mul_zero,sub_zero]

theorem remove_sq (V : Tensor) :
    q (removeTrace V) = q V - ⟪V,identTensor⟫^2/24 := by
  have hi : q identTensor = 24 := by rw [q,← real_inner_self_eq_norm_sq,ident_norm]
  rw [removeTrace,q_sub,q_smul,real_inner_smul_right,hi]
  ring

theorem remove_le (V : Tensor) : ‖removeTrace V‖ ≤ ‖V‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change q (removeTrace V) ≤ q V
  rw [remove_sq]
  exact sub_le_self _ (by positivity)

theorem traceless_eq (P : Space ≃L[ℝ] Space) :
    traceless P = removeTrace (err P.toLinearMap) := by
  rw [traceless,traceFree,removeTrace,err_trace]

theorem traceless_orth (P : Space ≃L[ℝ] Space) : ⟪traceless P,identTensor⟫ = 0 := by
  rw [traceless_eq,no_trace]

theorem anisotropy_sq (P : Space ≃L[ℝ] Space) :
    anisotropy P ^ 2 = Stability.distortion P ^ 2 - traceH P.toLinearMap^2/24 :=
  traceFree_norm P.toLinearMap

theorem anisotropy_le (P : Space ≃L[ℝ] Space) : anisotropy P ≤ Stability.distortion P := by
  rw [anisotropy,traceless_eq]
  exact remove_le _

theorem point_norm (x : Space) : ‖momentVec x‖ = q x := by
  have hh := tensor_sq x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  unfold q
  nlinarith [norm_nonneg (momentVec x),sq_nonneg ‖x‖]

theorem point_sq (x : Space) : q (momentVec x) = (q x)^2 := by rw [q,point_norm]

theorem eval_traceless (P : Space ≃L[ℝ] Space) (x : Space) :
    ⟪traceless P,momentVec x⟫ = q (P x) - lambda P * q x := by
  rw [traceless,traceFree,inner_sub_left,moment_error,real_inner_smul_left,
    real_inner_comm (momentVec x),Frame.moment_trace,dev,lambda]
  change q (P x) - _ - _ = _
  ring

end
end Leech24.ExteriorBounds
