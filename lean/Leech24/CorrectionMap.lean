import Leech24.ShortMoment

/-!
# The inverse square root determined by the finite input set
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

variable {s : Finset Space} {A B : Space →ₗ[ℝ] Space}
  {i : Ax} {u : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}

def Positive (A : Space →ₗ[ℝ] Space) :=
  A.IsSymmetric ∧ ∀ x, x ≠ 0 → 0 < ⟪A x,x⟫

theorem dim24 : finrank ℝ Space = 24 := by simp [Space,Ax]

def axes (s : Finset Space) := (moment_symm s).eigenvectorBasis dim24
def values (s : Finset Space) := (moment_symm s).eigenvalues dim24
def correction (s : Finset Space) :=
  Symmetry.cov (axes s) (fun i => (sqrt (values s i))⁻¹)

theorem eigen_moment (s : Finset Space) (i : Ax) :
    momentMap s (axes s i) = values s i • axes s i :=
  (moment_symm s).apply_eigenvectorBasis dim24 i

theorem values_pos (h : Positive (momentMap s)) (i : Ax) : 0 < values s i := by
  have hh := h.2 _ ((axes s).orthonormal.ne_zero i)
  rw [eigen_moment,real_inner_smul_left,orthonormal_iff_ite.mp (axes s).orthonormal,
    if_pos rfl,mul_one] at hh
  exact hh

theorem eigen_correction (s : Finset Space) (i : Ax) :
    correction s (axes s i) = (sqrt (values s i))⁻¹ • axes s i := by
  rw [correction,Symmetry.cov_apply]
  simp [orthonormal_iff_ite.mp (axes s).orthonormal,mul_ite,ite_smul]

theorem correction_symm (s : Finset Space) : (correction s).IsSymmetric :=
  Symmetry.cov_symmetric _ _

theorem positive_correction (h : Positive (momentMap s)) : Positive (correction s) := by
  refine ⟨correction_symm _,fun x hx => ?_⟩
  rw [correction,Symmetry.cov_inner]
  have he (i : Ax) : 0 < (sqrt (values s i))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (values_pos h i))
  have hh (i : Ax) :
      (sqrt (values s i))⁻¹ * ⟪x,axes s i⟫ * ⟪axes s i,x⟫ =
      (sqrt (values s i))⁻¹ * ⟪axes s i,x⟫^2 := by rw [real_inner_comm x,mul_assoc,sq]
  simp only [hh]
  apply sum_pos'
  · exact fun i _ => mul_nonneg (he i).le (sq_nonneg _)
  have hn : ∃ i, ⟪axes s i,x⟫ ≠ 0 := by
    by_contra! hf
    apply hx
    rw [← (axes s).sum_repr x]
    simp [OrthonormalBasis.repr_apply_apply,hf]
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,mem_univ _,mul_pos (he _) (sq_pos_of_ne_zero hi)⟩

theorem corrected (h : Positive (momentMap s)) (x : Space) :
    correction s (momentMap s (correction s x)) = x := by
  rw [← (axes s).sum_repr x]
  simp only [map_sum,map_smul,eigen_correction,eigen_moment]
  apply sum_congr rfl
  intro i _
  have hi := values_pos h i
  have he : (sqrt (values s i))⁻¹ * (values s i * (sqrt (values s i))⁻¹) = 1 := by
    field_simp
    rw [Real.sq_sqrt hi.le]
  rw [smul_smul (values s i),smul_smul (sqrt (values s i))⁻¹,he,one_smul]

end
end Leech24.Stability
