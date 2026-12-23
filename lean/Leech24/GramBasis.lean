import Leech24.FrameLemma
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonalizing the Gram operator and identifying its determinant
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {F : Space →ₗ[ℝ] Space} {b : OrthonormalBasis Ax ℝ Space} {r : Ax → ℝ}

def gram (F : Space →ₗ[ℝ] Space) := LinearMap.adjoint F ∘ₗ F

def Diagonalizes (F : Space →ₗ[ℝ] Space) (b : OrthonormalBasis Ax ℝ Space) (r : Ax → ℝ) :=
  ∀ i, gram F (b i) = r i • b i

theorem gram_left (F : Space →ₗ[ℝ] Space) (x y : Space) :
    ⟪gram F x,y⟫ = ⟪F x,F y⟫ := by rw [gram,LinearMap.comp_apply,LinearMap.adjoint_inner_left]

theorem gram_right (F : Space →ₗ[ℝ] Space) (x y : Space) :
    ⟪x,gram F y⟫ = ⟪F x,F y⟫ := by rw [gram,LinearMap.comp_apply,LinearMap.adjoint_inner_right]

theorem gram_decomp (F : Space →ₗ[ℝ] Space) :
    ∃ b r, Diagonalizes F b r := by
  have hs : (gram F).IsSymmetric := fun x y => (gram_left F x y).trans (gram_right F x y).symm
  have hd : finrank ℝ Space = 24 := by simp [Space,Ax]
  exact ⟨hs.eigenvectorBasis hd,hs.eigenvalues hd,fun i => hs.apply_eigenvectorBasis hd i⟩

theorem det_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ)
    {A : Matrix ι ι ℝ} (he : A = Matrix.diagonal u) :
    A.det = ∏ i, u i := by rw [he,Matrix.det_diagonal]

theorem det_of_adj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) :
    LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  rw [← LinearMap.det_toMatrix b.toBasis (LinearMap.adjoint A),LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,star_trivial,LinearMap.det_toMatrix]

theorem Diagonalizes.det (h : Diagonalizes F b r) :
    LinearMap.det F ^ 2 = ∏ i, r i := by
  have he : LinearMap.toMatrix b.toBasis b.toBasis (gram F) = Matrix.diagonal r := by
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,h j,map_smul]
    change (r j • b.toBasis.repr (b.toBasis j)) i = _
    rw [Basis.repr_self]
    simp [Matrix.diagonal_apply,Finsupp.single_apply]
    split <;> simp_all [eq_comm]
  have hh : LinearMap.det (gram F) = ∏ i, r i :=
    (LinearMap.det_toMatrix b.toBasis (gram F)).symm.trans
      (det_of_diag r he)
  have ha := det_of_adj b F
  exact (sq _).trans (((congrArg (fun x : ℝ => x*LinearMap.det F) ha.symm).trans
    (LinearMap.det_comp (LinearMap.adjoint F) F).symm).trans hh)

theorem Diagonalizes.axis (h : Diagonalizes F b r) (i : Ax) :
    q (F (b i)) = r i := by
  rw [q,← real_inner_self_eq_norm_sq,← gram_left,h i,real_inner_smul_left,
    real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one]

theorem Diagonalizes.moment (h : Diagonalizes F b r) (x : Space) :
    Leech24.moment b r x = gram F x := by
  conv => rhs; rw [← b.sum_repr x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,h i,b.repr_apply_apply,smul_smul,mul_comm]

theorem Diagonalizes.form (h : Diagonalizes F b r) (x : Space) :
    q (F x) = diagQ (Coordinates.ofONB b) r x := by
  rw [q,← real_inner_self_eq_norm_sq,← gram_right,← h.moment,← ray_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) x]
  change r i * ⟪b i,x⟫ ^ 2 = r i * (b.repr x i)^2
  rw [b.repr_apply_apply]

end
end Leech24.Extraction
