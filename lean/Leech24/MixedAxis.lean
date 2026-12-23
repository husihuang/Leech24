import Leech24.CoordinateTrace

/-!
# An automorphism with a column meeting any two specified rows
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Matrix
open scoped Matrix

theorem U_column (i j : Ax) : U (basisVec j) i = (coef i j:ℝ)/2 := by
  change turn _ _ = _
  simp [turn_apply,basis_at,mul_ite]

theorem U_pair : U (basisVec 0) 0 ≠ 0 ∧ U (basisVec 0) 1 ≠ 0 := by
  rw [U_column,U_column,show coef 0 0 = -1 by decide,show coef 1 0 = 1 by decide]
  norm_num

theorem mixed_axis (he : i ≠ j) :
    ∃ g ∈ group24, g (basisVec 0) i ≠ 0 ∧ g (basisVec 0) j ≠ 0 := by
  let x : Fin 2 → Ax := ![0,1]
  let y : Fin 2 → Ax := ![i,j]
  have hx : Function.Injective x := by intro a b; fin_cases a <;> fin_cases b <;> decide
  have hy : Function.Injective y := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [y,he,he.symm]
  obtain ⟨e,ha,hb⟩ := transitive polynomial_golay polynomial_golay (by decide) x y hx hy
  have hi : e 0 = i := hb 0
  have hj : e 1 = j := hb 1
  refine ⟨axesIso e * U,group24.mul_mem (aut_of_code ha) U_mem,?_⟩
  change axesIso e (U (basisVec 0)) i ≠ 0 ∧ axesIso e (U (basisVec 0)) j ≠ 0
  rw [axes_at,axes_at,← hi,← hj,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact U_pair

end
end Leech24.Symmetry
