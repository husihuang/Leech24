import Leech24.EquationC6

/-!
# A symmetric operator formed from weighted contact vectors
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

def cov (y : I → Space) (a : I → ℝ) : Space →ₗ[ℝ] Space :=
  ∑ i, a i • ((innerₗ Space) (y i)).smulRight (y i)

def Resolves (y : I → Space) (a : I → ℝ) (u : OB) (r : Ax → ℝ) :=
  ∀ i, cov y a (u i) = r i • u i

theorem cov_apply (y : I → Space) (a : I → ℝ) (x : Space) :
    cov y a x = ∑ i, (a i * ⟪x,y i⟫) • y i := by
  simp only [cov,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    innerₗ_apply,smul_smul]
  exact sum_congr rfl (fun i _ => by rw [real_inner_comm])

theorem cov_inner (y : I → Space) (a : I → ℝ) (x z : Space) :
    ⟪cov y a x,z⟫ = ∑ i, a i * ⟪x,y i⟫ * ⟪y i,z⟫ := by
  simp only [cov_apply,sum_inner,real_inner_smul_left]

theorem cov_symmetric (y : I → Space) (a : I → ℝ) : (cov y a).IsSymmetric := by
  intro x z
  rw [real_inner_comm (cov y a z) x,cov_inner,cov_inner]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm x (y i),real_inner_comm z (y i)]; ring

theorem resolution (y : I → Space) (a : I → ℝ) : ∃ u r, Resolves y a u r := by
  have hs := cov_symmetric y a
  have hd : finrank ℝ Space = 24 := by simp [Space,Ax]
  exact ⟨hs.eigenvectorBasis hd,hs.eigenvalues hd,fun i => hs.apply_eigenvectorBasis hd i⟩

theorem Resolves.fourier (h : Resolves y₀ a u r) (x : Space) (i : Ax) :
    ∑ l, a l * ⟪x,y₀ l⟫ * ⟪y₀ l,u i⟫ = r i * ⟪x,u i⟫ := by
  rw [← cov_inner,cov_symmetric y₀ a x (u i),h i,real_inner_smul_right]

theorem Resolves.scalar (h : Resolves y₀ a u r) (i : Ax) :
    ∑ l, a l * ⟪y₀ l,u i⟫^2 = r i := by
  have hh := h.fourier (u i) i
  rw [orthonormal_iff_ite.mp u.orthonormal,if_pos rfl,mul_one] at hh
  rw [← hh]
  exact sum_congr rfl fun l _ => by rw [real_inner_comm (y₀ l) (u i),sq,mul_assoc]

theorem Resolves.test (h : Resolves y₀ a u r) (x : Space) :
    ∑ l, a l * ⟪y₀ l,x⟫^2 = ∑ i, r i * ⟪u i,x⟫^2 := by
  calc
    _ = ⟪cov y₀ a x,x⟫ := by
      rw [cov_inner]
      exact sum_congr rfl (fun i _ => by rw [real_inner_comm (y₀ i) x,sq,mul_assoc])
    _ = _ := by
      rw [← u.sum_inner_mul_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [cov_inner,h.fourier,real_inner_comm (u i) x,sq,mul_assoc]

end
end Leech24.Symmetry
