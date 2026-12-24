import Leech24.Frobenius
import Leech24.VolumeChange
import Leech24.Diagram

/-!
# The simplex of Appendix H.1 in its 24-dimensional affine hull
-/
namespace Leech24.StarTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Angle
open Real (sqrt)
variable {z : ZVec} {i j : Ax} {x y : Space}

def a : ℝ := (√33-1)/24
def b : ℝ := 7/(6*√33)
def line : Space := iv (fun _ => 1)
def c : Space := b • line

theorem a_eq : 1+24*a = √33 := by unfold a;ring
theorem a_sq : 2*a+24*a^2 = 4/3 := by
  unfold a
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
theorem b_eq : b*(1+24*a) = 7/6 := by
  rw [a_eq,b];field_simp
theorem b_sq : b^2*24 = 98/99 := by norm_num [b,div_pow,mul_pow,Real.sq_sqrt]

theorem line_at (i : Ax) : line i = 1 := by simp [line]
theorem line_q : q line = 24 := by
  rw [line,iv_norm,normNum_eq]
  norm_num [Ax]
theorem line_inner (z : ZVec) : ⟪iv z,line⟫ = (tot z:ℝ) := by
  simp [coords_inner,line_at,tot_eq]

def place : ZVec →+ Space where
  toFun z := iv z + (a*(tot z:ℝ)) • line
  map_zero' := by simp
  map_add' := by intro z y;simp [mul_add,add_smul,add_add_add_comm]

theorem place_eq (z : ZVec) : place z = iv z + (a*(tot z:ℝ)) • line := rfl

def p (i : Ax) := place (unitZ i)

theorem p_eq (i : Ax) : p i = basisVec i + a • line := by
  rw [p,place_eq,tot_unitZ,basisVec];simp

theorem q_place (z : ZVec) :
    q (place z) = (normNum z:ℝ) + 4/3*(tot z:ℝ)^2 := by
  rw [place_eq,q_add,q_smul,line_q,iv_norm,real_inner_smul_right,line_inner]
  linear_combination (tot z:ℝ)^2 * a_sq

theorem c_q : q c = 98/99 := by rw [c,q_smul,line_q,b_sq]

theorem c_inner (z : ZVec) : ⟪place z,c⟫ = 7/6*(tot z:ℝ) := by
  rw [place_eq,c,real_inner_smul_right,inner_add_left,line_inner,real_inner_smul_left,
    real_inner_self_eq_norm_sq,show ‖line‖^2 = 24 from line_q]
  linear_combination (tot z:ℝ) * b_eq

theorem distance (z : ZVec) :
    q (place z-c) = 98/99+((normNum z:ℝ)-(tot z:ℝ))+
      4/3*((tot z:ℝ)^2-(tot z:ℝ)) := by
  rw [q_sub,q_place,c_q,c_inner]
  ring

theorem p_q (i : Ax) : q (p i) = 7/3 := by
  have ht : (normNum (unitZ i):ℝ) = 1 := (iv_norm _).symm.trans (basis_norm i)
  rw [p,q_place,ht,tot_unitZ]
  norm_num

theorem diff_q (h : i ≠ j) : q (p i - p j) = 2 := by
  rw [p_eq,p_eq,add_sub_add_right_eq_sub,q_sub,basis_norm,basis_norm,basis_orth h]
  norm_num

theorem cross (h : i ≠ j) : ⟪p i,p j⟫ = 4/3 := by
  have := diff_q h
  rw [q_sub,p_q,p_q] at this
  linarith

theorem eq_radius (i : Ax) : q (p i - c) = 98/99 := by
  rw [q_sub,p_q,c_q,p,c_inner,tot_unitZ]
  norm_num

def lattice : Submodule ℤ Space := place.range.toIntSubmodule

theorem membership : x ∈ lattice ↔ ∃ z, place z = x := Iff.rfl

theorem minimum : MinSq (lattice : Set Space) 2 := by
  rintro x ⟨z,rfl⟩ hn
  by_cases ht : tot z = 0
  · rw [place_eq,ht] at hn ⊢
    simp only [Int.cast_zero,mul_zero,zero_smul,add_zero] at hn ⊢
    exact grid_min _ ⟨z,rfl,by rw [ht];exact dvd_zero _⟩ hn
  have hs : 1 ≤ (tot z:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ tot z ^ 2 by
      have := pow_ne_zero 2 ht
      have := sq_nonneg (tot z)
      omega)
  have hv : iv z ≠ 0 := fun h =>
    ht (by rw [iv_injective (h.trans (map_zero iv).symm),map_zero])
  have hh : (0:ℝ) < (normNum z:ℝ) := (q_pos hv).trans_eq (iv_norm z)
  have hi : (1:ℤ) ≤ normNum z := Int.add_one_le_of_lt (by exact_mod_cast hh)
  rw [q_place]
  linarith only [hs,show (1:ℝ) ≤ normNum z by exact_mod_cast hi]

instance : DiscreteTopology lattice :=
  discrete_of_min lattice (by norm_num : (0:ℝ) < 2) minimum

end
end Leech24.StarTest
