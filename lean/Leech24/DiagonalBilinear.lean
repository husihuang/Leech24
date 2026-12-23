import Leech24.OrbitTensor
import Leech24.SpectralParts

/-!
# The bilinear form of a diagonal operator, and its squared norm
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

abbrev OB := OrthonormalBasis Ax ℝ Space

def op (b : OB) (d : Ax → ℝ) : Space →ₗ[ℝ] Space :=
  ∑ i, d i • ((innerₗ Space) (b i)).smulRight (b i)

def bil (b : OB) (d : Ax → ℝ) : Bil := (innerₗ Space).comp (op b d)

theorem op_eq (b : OB) (d : Ax → ℝ) (x : Space) :
    op b d x = ∑ i, (d i * ⟪x,b i⟫) • b i := by
  simp only [op,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    innerₗ_apply,smul_smul]
  exact sum_congr rfl (fun i _ => by rw [real_inner_comm])

theorem bil_eq (b : OB) (d : Ax → ℝ) (x y : Space) :
    bil b d x y = ∑ i, d i * ⟪x,b i⟫ * ⟪y,b i⟫ := by
  rw [bil,LinearMap.comp_apply,innerₗ_apply,op_eq,sum_inner]
  exact sum_congr rfl (fun i _ => by rw [real_inner_smul_left,real_inner_comm (b i) y])

theorem bil_sym (b : OB) (d : Ax → ℝ) : Sym (bil b d) := by
  intro x y
  rw [bil_eq,bil_eq]
  exact sum_congr rfl (fun i _ => by ring)

theorem bil_diag (b : OB) (d : Ax → ℝ) (x : Space) : bil b d x x = quad b d x := by
  simp only [bil_eq,quad,sq,mul_assoc]

theorem op_at (b : OB) (d : Ax → ℝ) (x : Space) (i : Ax) :
    ⟪op b d x,b i⟫ = d i * ⟪x,b i⟫ := by
  simp only [op_eq,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]
  simp [mul_ite]

theorem op_norm (b : OB) (d : Ax → ℝ) (x : Space) :
    q (op b d x) = quad b (fun i => d i^2) x := by
  rw [← quad_one b]
  simp only [quad,op_at,one_mul,mul_pow]

theorem op_sum (b : OB) (d : Ax → ℝ) (x : Space) (u : OB) :
    ∑ i, bil b d x (u i)^2 = quad b (fun i => d i^2) x := by
  rw [← op_norm,← quad_one u]
  simp only [quad,bil,LinearMap.comp_apply,innerₗ_apply,one_mul]

end
end Leech24.Symmetry
