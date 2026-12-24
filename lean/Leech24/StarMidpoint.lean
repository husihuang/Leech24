import Leech24.StarSigns

/-!
# Midpoint and closest point on the affine line through a radial edge
-/
namespace Leech24.StarTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Angle
open Real (sqrt)
variable {z : ZVec} {i j : Ax} {x y : Space}

theorem inner_combination (i : Ax) (t : Ax → ℝ) (hi : t i = 0)
    (hs : ∑ j, t j = 1) : ⟪∑ j, t j • p j,p i⟫ = 4/3 := by
  rw [sum_inner]
  calc
    _ = ∑ j, t j * (4/3) := by
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left]
      by_cases hj : j = i
      · rw [hj,hi,zero_mul,zero_mul]
      rw [cross hj]
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem projection (i : Ax) (hx : ⟪x,p i⟫ = 4/3) (a : ℝ) :
    q (x - a • p i) = q (x - (4/7:ℝ) • p i) + (7/3)*(a-4/7)^2 := by
  rw [q_sub,q_sub,q_smul,q_smul,real_inner_smul_right,real_inner_smul_right,p_q,hx]
  ring

theorem midpoint (i : Ax) (t : Ax → ℝ) (hi : t i = 0) (hs : ∑ j, t j = 1) :
    let x := ∑ j, t j • p j
    IsLeast (Set.range fun a : ℝ => q (x-a • p i)) (q (x-(1/2:ℝ) • p i)-1/84) := by
  let x := ∑ j, t j • p j
  have hx : ⟪x,p i⟫ = 4/3 := inner_combination i t hi hs
  have he : q (x-(1/2:ℝ) • p i)-1/84 = q (x-(4/7:ℝ) • p i) := by
    rw [projection i hx (1/2)];ring
  change IsLeast _ (q (x-(1/2:ℝ) • p i)-1/84)
  rw [he]
  refine ⟨⟨4/7,rfl⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (7/3:ℝ)*(a-4/7)^2))
    (projection i hx a).ge

theorem sign_test :
    AffineIndependent ℝ point ∧
    (∀ i, point i ∈ lattice) ∧
    MinSq (lattice : Set Space) 2 ∧
    (∃ v ∈ lattice, q v = 2) ∧
    (∀ x ∈ lattice, 98/99 ≤ q (x-c) ∧ (q (x-c) = 98/99 ↔ x ∈ Set.range point)) ∧
    av (fun i => star.weight i * (star.RY i-star.S i*star.h i)) = 80937/344375 ∧
    θ/50 * (∑ i, ∑ j, gain i j) = 80937/344375 :=
  ⟨independent,point_mem,minimum,⟨p 0-p 1,lattice.sub_mem ⟨unitZ 0,rfl⟩ ⟨unitZ 1,rfl⟩,
    diff_q (by decide)⟩,fun _ hx => empty hx,weighted⟩

end
end Leech24.StarTest
