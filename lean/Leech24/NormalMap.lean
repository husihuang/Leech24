import Leech24.VertexMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Explicit orthonormal coordinates transverse to an edge
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

abbrev Cross := EuclideanSpace ℝ (Fin 23)

def turn (d : Space) : Space ≃ₗᵢ[ℝ] Space :=
  (Submodule.span ℝ {d - EuclideanSpace.single 0 ‖d‖})ᗮ.reflection

theorem turn_edge (d : Space) : turn d d = EuclideanSpace.single 0 ‖d‖ :=
  Submodule.reflection_sub (by rw [EuclideanSpace.norm_single,norm_norm])

def dropEdge (d : Space) : Space →ₗ[ℝ] Cross where
  toFun x := WithLp.toLp 2 fun k => turn d x k.succ
  map_add' x y := by simp; rfl
  map_smul' c x := by simp; rfl

theorem drop_apply (d x : Space) (k : Fin 23) : dropEdge d x k = turn d x k.succ := rfl

@[simp] theorem drop_self (d : Space) : dropEdge d d = 0 := by
  ext k
  rw [drop_apply,turn_edge,EuclideanSpace.single_apply,if_neg (Fin.succ_ne_zero _)]
  rfl

theorem drop_perp (d x : Space) : dropEdge d (perp d x) = dropEdge d x := by
  simp [perp]

theorem drop_q {d : Space} (hd : d ≠ 0) (x : Space) :
    q (perp d x) = q (dropEdge d x) := by
  have hh := perp_orthogonal (q_pos hd).ne' x
  rw [← (turn d).inner_map_map,turn_edge,EuclideanSpace.inner_single_right] at hh
  have hz : turn d (perp d x) 0 = 0 := by
    simpa using (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hd)
  rw [← drop_perp,q,q,← (turn d).norm_map (perp d x),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  rfl

theorem drop_kernel {d x : Space} (hd : d ≠ 0) (hx : dropEdge d x = 0) :
    ∃ t : ℝ, x = t • d := by
  have hh := drop_q hd x
  rw [hx,show q (0:Cross) = 0 from q_eq_zero.mpr rfl,q_eq_zero] at hh
  exact ⟨_,sub_eq_zero.mp hh⟩

theorem drop_mid (w : Node → Space) (i j k : Node) :
    dropEdge (w j-w i) (Diagram.fromMid w i j k) = dropEdge (w j-w i) (w k-w i) := by
  rw [show Diagram.fromMid w i j k = (w k-w i)-(1/2:ℝ) • (w j-w i) by
    unfold Diagram.fromMid; module]
  rw [map_sub,map_smul,drop_self,smul_zero,sub_zero]

end
end Leech24.Tiling
