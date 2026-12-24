import Leech24.StarSphere
import Leech24.VertexIdentity

/-!
# The positive term in the weighted off-diagonal identity
-/
namespace Leech24.StarTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Angle
open Real (sqrt)
variable {z : ZVec} {i j : Ax} {x y : Space}

def sites (i : Node) := point i-c
theorem short (i : Node) : q (sites i) ≤ 1 := by
  rw [sites,point_radius];norm_num

theorem separated (i j : Node) (h : i ≠ j) : 2 ≤ q (sites i-sites j) := by
  rw [sites,sites,sub_sub_sub_cancel_right]
  exact minimum _ (lattice.sub_mem (point_mem i) (point_mem j))
    (sub_ne_zero.mpr (independent.injective.ne h))

def star : Diagram := Diagram.ofSites sites short separated

theorem star_matrix (i j : Node) :
    star.x i j = if i = j then 0 else q (point i-point j)/2-1 := by
  change edgeMatrix sites i j = _
  rw [edgeMatrix,sites,sites,sub_sub_sub_cancel_right]

theorem xzero (i : Ax) : star.x 0 i.succ = 1/6 := by
  rw [star_matrix,if_neg (Fin.succ_ne_zero i).symm,point_zero,point_succ,
    zero_sub,q_neg,p_q]
  norm_num

theorem xoff (i j : Ax) : star.x i.succ j.succ = 0 := by
  by_cases he : i = j
  · rw [he,star.diag]
  rw [star_matrix,if_neg (fun hh => he (Fin.succ_injective _ hh)),point_succ,
    point_succ,diff_q he]
  norm_num

theorem hzero : star.h 0 = 3 := by
  rw [Diagram.h,star.row_full_x,Fin.sum_univ_succ,star.diag]
  simp only [xzero,sum_const,card_univ]
  norm_num [Ax]

theorem hoff (i : Ax) : star.h i.succ = -5/6 := by
  rw [Diagram.h,star.row_full_x,Fin.sum_univ_succ,star.symm _ 0,xzero]
  simp only [xoff,sum_const_zero,add_zero]
  norm_num

theorem yzero (i : Ax) : star.Y 0 i.succ = 51/551 := by
  rw [Diagram.Y,off,if_neg (Fin.succ_ne_zero i).symm,xzero]
  norm_num [Vertex.Y,Vertex.z,Vertex.K,Vertex.β,Vertex.C,Angle.shift]

def gain (i j : Node) := star.Y i j * (star.h i - star.h j)^2

theorem gain_zero : (∑ j, gain 0 j) = 24*(51/551)*(3-(-5/6))^2 := by
  rw [Fin.sum_univ_succ]
  simp only [gain,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,yzero,
    hzero,hoff,sum_const,card_univ]
  norm_num [Ax]

theorem gain_off (i : Ax) : (∑ j, gain i.succ j) = (51/551)*(3-(-5/6))^2 := by
  rw [Fin.sum_univ_succ]
  simp only [gain,star.Y_symm i.succ 0,yzero,hoff,hzero,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sum_const_zero,add_zero]
  norm_num

theorem weighted :
    av (fun i => star.weight i * (star.RY i-star.S i*star.h i)) = 80937/344375 ∧
    θ/50 * (∑ i, ∑ j, gain i j) = 80937/344375 := by
  suffices he : θ/50 * (∑ i, ∑ j, gain i j) = 80937/344375 from
    ⟨star.identity_H2.trans he,he⟩
  rw [Fin.sum_univ_succ,gain_zero]
  simp only [gain_off,sum_const,card_univ]
  norm_num [θ,Ax]

end
end Leech24.StarTest
