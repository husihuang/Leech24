import Leech24.EdgeForm

/-!
# Restriction to a principal submatrix and the quadratic loss
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

theorem principal_lower (s : Finset Node) (u : Nodes) :
    -(∑ k ∈ s, u k ^ 2) ≤ cutForm s P.x u u := by
  rw [cutForm_eq,← compress_sq]
  exact (abs_le.mp (P.bound _)).1

theorem eGram_ell (h : i ≠ j) :
    cutForm (rest i j) (P.eGram i j) (P.ell i j) (P.ell i j) =
    P.energy i j - cutForm (rest i j) P.x (P.ell i j) (P.ell i j) := by
  let u := P.ell i j
  let t := fun k => ((1-P.x i j)/4+P.incident i j k/2)*u k
  have hv : ∑ k ∈ rest i j, u k = 0 := P.ell_sum h
  have he k l : P.eGram i j k l * u k * u l =
      (if l = k then u k ^ 2 else 0) - P.x k l * u k * u l +
      t k * u l + u k * t l := by
    by_cases hk : l = k
    · subst l; rw [eGram,if_pos rfl,if_pos rfl]; unfold t; ring
    · rw [eGram,if_neg hk,if_neg hk]; unfold t; ring
  have hd : (∑ k ∈ rest i j, ∑ l ∈ rest i j, if l = k then u k^2 else 0) = P.energy i j := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_ite_eq',if_pos hk]
  have hl : (∑ k ∈ rest i j, ∑ l ∈ rest i j, t k*u l) = 0 := by
    simp only [← Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
  have hr : (∑ k ∈ rest i j, ∑ l ∈ rest i j, u k*t l) = 0 := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_mul,hv,zero_mul,Finset.sum_const_zero]
  change cutForm _ _ u u = _ - cutForm _ _ u u
  simp only [cutForm,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,hd,hl,hr,add_zero]

def edgeT (e : EdgeMom) (i j : Node) := diagPlus e (P.eGram i j)

theorem edgeT_symm (e : EdgeMom) (i j k l : Node) :
    P.edgeT e i j k l = P.edgeT e i j l k := by
  by_cases h : k = l
  · subst k; rfl
  · simp only [edgeT,diagPlus,if_neg h,if_neg (Ne.symm h),P.eGram_symm i j k l]

theorem ell_quadratic (h : i ≠ j) (e : EdgeMom) :
    cutForm (rest i j) (P.edgeT e i j) (P.ell i j) (P.ell i j) ≤
      2*0.161*P.energy i j := by
  have hd : ∑ k ∈ rest i j, P.eGram i j k k * P.ell i j k * P.ell i j k ≤
      2.915*P.energy i j := by
    rw [energy,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (P.eGram_diag_le h k) (sq_nonneg _)
  have hu : cutForm (rest i j) (P.eGram i j) (P.ell i j) (P.ell i j) ≤ 2*P.energy i j := by
    rw [P.eGram_ell h]
    unfold energy
    linarith [P.principal_lower (rest i j) (P.ell i j)]
  rw [edgeT,cut_diag]
  have hh := mul_le_mul_of_nonneg_right e.sq_le (P.energy_nonneg i j)
  linarith only [mul_le_mul_of_nonneg_left hd e.diff_pos.le,
    mul_le_mul_of_nonneg_left hu e.beta_pos.le,hh]

end Diagram

end
end Leech24.Angle
