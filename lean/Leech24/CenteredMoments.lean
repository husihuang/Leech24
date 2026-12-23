import Leech24.Gegenbauer
import Leech24.DyadicTheorem

/-!
# Trace-free second moments in the capacity estimate
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def identTensor : Tensor :=
  WithLp.toLp 2 (fun z => if z.1=z.2 then 1 else 0)
def centeredPoint (x : Space) := momentVec x - (1/24:ℝ) • identTensor

theorem ident_inner (K : Tensor) : ⟪K,identTensor⟫ = ∑ i, K (i,i) := by
  rw [tensor_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, K (i,j)*(if i=j then 1 else 0)) = _
  simp

theorem ident_norm : ⟪identTensor,identTensor⟫ = 24 := by
  rw [ident_inner]
  have hi (i) : identTensor (i,i) = 1 := if_pos rfl
  simp [hi,Ax]

theorem moment_trace (x : Space) : ⟪momentVec x,identTensor⟫ = q x := by
  rw [ident_inner,q_coord]
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

theorem centered_pair {x y : Space} (hx : q x = 1) (hy : q y = 1) :
    ⟪centeredPoint x,centeredPoint y⟫ = ⟪x,y⟫^2-1/24 := by
  rw [centeredPoint,centeredPoint,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    tensor_sq,← real_inner_comm identTensor (momentVec y),moment_trace,moment_trace,
    hx,hy,ident_norm]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def traceH (F : Space →ₗ[ℝ] V) := ∑ i, devDiag F i
def traceFree (F : Space →ₗ[ℝ] V) := err F - (traceH F/24) • identTensor

theorem err_trace (F : Space →ₗ[ℝ] V) : ⟪err F,identTensor⟫ = traceH F := by
  rw [ident_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [err_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  change q _ - q _ = _
  rw [basis_norm]
  rfl

theorem traceFree_norm (F : Space →ₗ[ℝ] V) :
    q (traceFree F) = frobSq F - (traceH F)^2/24 := by
  rw [traceFree,q_sub,q_smul,real_inner_smul_right,err_trace,
    show q identTensor = 24 from (real_inner_self_eq_norm_sq _).symm.trans ident_norm,frobSq]
  ring

theorem centered_err (F : Space →ₗ[ℝ] V) {x : Space} (hx : q x = 1) :
    ⟪traceFree F,centeredPoint x⟫ = dev F x - traceH F/24 := by
  rw [traceFree,centeredPoint,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    moment_error,err_trace,← real_inner_comm identTensor (momentVec x),moment_trace,hx,ident_norm]
  ring

def scaledBias {R : Type*} [Field R] (l : R) := 2/l - 1 - 735/24000
def momentFloor {R : Type*} [Field R] (l : R) := 1/24 + scaledBias l ^ 2 / (273/500)

structure LayerControl (F : Space →ₗ[ℝ] V) : Prop where
  tr : traceH F ≤ 0.735
  spread : q (traceFree F) ≤ 0.546

variable {F : Space →ₗ[ℝ] V} {l : ℝ}

theorem bias_positive (hl : 0 < l) (hu : l < 9/5) : 0 < scaledBias l := by
  have ht : 10/9 < 2/l := (lt_div_iff₀ hl).mpr (by linarith)
  unfold scaledBias
  linarith

theorem LayerControl.bias (h : LayerControl F) {x : Space} (hx : q x = 1)
    (hm : 2/l ≤ q (F x)) : scaledBias l ≤ ⟪traceFree F,centeredPoint x⟫ := by
  rw [centered_err _ hx,dev,hx,scaledBias]
  linarith [h.tr]

end
end Leech24.Frame
