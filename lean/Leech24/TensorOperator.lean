import Leech24.OuterTensor

/-!
# From symmetric tensors to self-adjoint operators on Euclidean space
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

variable {A : Space →ₗ[ℝ] Space} {i₁ j₁ : Ax}

def Sym (V : Tensor) := ∀ i j, V (i,j) = V (j,i)

theorem Sym.sub (hv : Sym V) (hw : Sym W) : Sym (V-W) := by
  intro i j
  simp only [PiLp.sub_apply,hv i j,hw i j]

theorem Sym.mul (hv : Sym V) (t : ℝ) : Sym (t • V) := by
  intro i j
  simp only [PiLp.smul_apply,hv i j]

theorem sym_ident : Sym identTensor := by
  intro i j
  change (if i=j then (1:ℝ) else 0) = if j=i then 1 else 0
  by_cases h : i=j <;> simp [h,Ne.symm]

theorem sym_point (x : Space) : Sym (momentVec x) := fun i j => mul_comm (x i) (x j)

theorem sym_sum {I : Type} [Fintype I] (F : I → Tensor) (hf : ∀ i, Sym (F i)) :
    Sym (∑ i, F i) := by
  suffices hs : ∀ s : Finset I, Sym (∑ i ∈ s, F i) from hs _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact fun _ _ => rfl
  | @insert a s ha ih =>
    rw [sum_insert ha]
    intro i j
    simp only [PiLp.add_apply,hf a i j,ih i j]

omit [NeZero n] [NeZero r] in
theorem sym_mat (H : Hole Standard.Λ (Fin r) (Fin n)) (p : Fin r → Fin n → ℝ) :
    Sym (mat H p) :=
  sym_sum _ fun _ => sym_sum _ fun _ => (sym_point _).mul _

omit [NeZero n] [NeZero r] in
theorem sym_gap (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (θ : Fin r → ℝ) :
    Sym (gapTensor H x θ) :=
  ((sym_point _).sub (sym_mat _ _)).sub (sym_ident.mul _)

def op (V : Tensor) : Space →ₗ[ℝ] Space :=
  ∑ i : Ax, ∑ j : Ax, V (i,j) • ((innerₗ Space) (basisVec i)).smulRight (basisVec j)

set_option maxRecDepth 4000 in
theorem op_inner (V : Tensor) (x y : Space) :
    ⟪op V x,y⟫ = ∑ i, ∑ j, V (i,j)*(x i*y j) := by
  rw [op,LinearMap.sum_apply,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply,sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply,LinearMap.smulRight_apply,innerₗ_apply,
    real_inner_smul_left,real_inner_smul_left,coord_left,coord_left]

theorem op_basis (V : Tensor) (i j : Ax) :
    ⟪op V (basisVec i),basisVec j⟫ = V (i,j) := by
  simp [op_inner,basis_at,mul_ite]

theorem op_square (V : Tensor) (x : Space) :
    ⟪op V x,x⟫ = ⟪V,momentVec x⟫ := by rw [op_inner,tensor_inner]; rfl

theorem Sym.op_symm (hv : Sym V) : (op V).IsSymmetric := by
  intro x y
  rw [real_inner_comm (op V y),op_inner,op_inner,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hv j i,mul_comm (x j)]

end
end Leech24.ExteriorBounds
