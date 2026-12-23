import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Leech24.OneAxis

/-!
# The matrix determinant lemma for endomorphisms
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped Classical

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

theorem matrix_identity (b : Basis ι ℝ V) (v : V) (f : V →ₗ[ℝ] ℝ) :
    LinearMap.toMatrix b b (LinearMap.id + f.smulRight v) =
      1 + Matrix.replicateCol Unit (fun i => b.repr v i) *
        Matrix.replicateRow Unit (fun j => f (b j)) := by
  rw [map_add,LinearMap.toMatrix_id]
  apply congrArg ((1 : Matrix ι ι ℝ) + ·)
  apply Matrix.ext; intro i j
  rw [LinearMap.toMatrix_apply,LinearMap.smulRight_apply,map_smul]
  simp [Matrix.mul_apply,mul_comm]

theorem rank_one (b : Basis ι ℝ V) (v : V) (f : V →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + f.smulRight v) = 1 + f v := by
  rw [← LinearMap.det_toMatrix b (LinearMap.id + f.smulRight v),matrix_identity,
    Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct]
  conv => rhs; rhs; rhs; rw [← b.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

end
end Leech24.Intrusion
