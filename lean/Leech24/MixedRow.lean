import Leech24.BlockAverage

/-!
# One exterior sign with arbitrary dependence on the interior
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Space →ₗ[ℝ] V} {i : Ax} {s : Finset Ax}

def crossRow (F : Space →ₗ[ℝ] V) (i j : Ax) := ⟪F (basisVec i),F (basisVec j)⟫
def mixed (F : Space →ₗ[ℝ] V) (i : Ax) (s : Finset Ax) (a : Word) :=
  ⟪F (basisVec i),F (stripe s a)⟫

theorem row_sq (hf : frobSq F ≤ (3/4)^2) (hi : i ∉ s) :
    ∑ j ∈ s, crossRow F i j ^ 2 ≤ 9/32 := by
  let r (j : Ax) := ∑ k, err F (j,k)^2
  have hn j : 0 ≤ r j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert i s))
    (f := r) (fun j _ _ => hn j)
  rw [Finset.sum_insert hi] at ht
  have he : ∑ j, r j = frobSq F := by
    rw [frobSq,q,← real_inner_self_eq_norm_sq,tensor_inner]
    simp only [r,sq]
  rw [he] at ht
  have hb (j) (hj : j ∈ s) : crossRow F i j = err F (i,j) := by
    rw [err_apply,basis_orth (show i ≠ j by rintro rfl; contradiction),sub_zero]
    rfl
  have h₁ : ∑ j ∈ s, crossRow F i j ^ 2 ≤ r i := by
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x^2) (hb j hj))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h₂ : ∑ j ∈ s, crossRow F i j ^ 2 ≤ ∑ j ∈ s, r j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hb j hj,err_symm]
    exact Finset.single_le_sum (f := fun k => err F (j,k)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  linarith

theorem mixed_sq (F : Space →ₗ[ℝ] V) (i : Ax) (s : Finset Ax) (a : Word) :
    mixed F i s a ^ 2 = spinForm s
      (fun j k => crossRow F i j * crossRow F i k) a := by
  rw [mixed,stripe,map_sum,inner_sum,sq,Finset.sum_mul,spinForm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul,real_inner_smul_right,real_inner_smul_right]
  unfold crossRow
  ring

theorem mixed_variance (hf : frobSq F ≤ (3/4)^2) (hi : i ∉ s)
    (C : BCode) (a : Word) {b : ℕ} (hb : ∀ j ∈ s, multiplicity C s j ≤ b) :
    ∑ c : C, mixed F i s (a+c.val)^2 ≤ (Nat.card C:ℝ) * (b * (9/32:ℝ)) := by
  let v := crossRow F i
  have he (j k : Ax) : spin a j * spin a k * (v j*v k) ≤ (v j^2+v k^2)/2 := by
    rcases spin_cases a j with h|h <;> rcases spin_cases a k with h'|h' <;>
      rw [h,h'] <;> nlinarith [sq_nonneg (v j+v k),sq_nonneg (v j-v k)]
  simp only [mixed_sq]
  exact (spin_budget C s _ a (fun j => v j^2) (fun _ => sq_nonneg _)
    (fun j _ k _ => he j k) hb).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (row_sq hf hi) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end
end Leech24.Frame
