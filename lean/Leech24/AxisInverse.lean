import Leech24.RowBound

/-!
# The inverse form on each coordinate axis
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {i : Ax}

theorem row_pair (F : Space →ₗ[ℝ] V) (i : Ax) (x : Space) :
    ⟪F (basisVec i),F x⟫ = ⟪residualRow F i,x⟫ + (1+devDiag F i)*x i := by
  have he : F x = ∑ j, x j • F (basisVec j) := by
    simp only [← map_smul,← map_sum,basis_sum]
  have ht : (1+devDiag F i)*x i =
      ∑ j : Ax, if j=i then (1+devDiag F i)*x i else 0 := by simp
  rw [he,inner_sum,coords_inner,ht,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]
  by_cases hh : j=i
  · subst j
    rw [if_pos rfl,show residualRow F i i = 0 from if_pos rfl,real_inner_self_eq_norm_sq]
    unfold devDiag q
    ring
  rw [if_neg hh,show residualRow F i j = _ from
    (if_neg hh : (if j=i then (0:ℝ) else ⟪F (basisVec i),F (basisVec j)⟫) = _)]
  ring

theorem inverse_estimate (h : MetricWindow F) (ho : Function.Surjective F) {z : V} {b : Space}
    (hz : ∀ x, ⟪z,F x⟫ = ⟪b,x⟫) : 0.49*q z ≤ q b := by
  obtain ⟨x,rfl⟩ := ho z
  by_cases hx : x=0
  · rw [hx,map_zero,q_zero,mul_zero]
    exact q_nonneg b
  have hh := real_inner_mul_inner_self_le b x
  rw [← hz,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hh
  change q (F x) * q (F x) ≤ q b * q x at hh
  apply le_of_mul_le_mul_right _ (q_pos hx)
  nlinarith only [hh,mul_le_mul_of_nonneg_left (h.spectral x) (q_nonneg (F x))]

theorem axis_inverse (hN : ExactGrid N) (hF : LargeImage N F) (h : MetricWindow F)
    (ho : Function.Surjective F) {z : V} (hz : ∀ x, ⟪z,F x⟫ = x i) :
    q z < 5/4 := by
  let a := 1+devDiag F i
  have hv (x : Space) : ⟪F (basisVec i)-a • z,F x⟫ = ⟪residualRow F i,x⟫ := by
    rw [inner_sub_left,real_inner_smul_left,hz,row_pair]
    unfold a; ring
  have he := inverse_estimate h ho hv
  have ha : q (F (basisVec i)) = a := by unfold a devDiag; ring
  rw [q_sub,real_inner_smul_right,real_inner_comm z _,hz,basis_at,if_pos rfl,q_smul,ha] at he
  have hh := equation_B0 hN hF h i (Finset.univ.erase i) (Finset.notMem_erase i _)
  rw [← residualRow_sq,Finset.card_erase_of_mem (Finset.mem_univ i),
    show (Finset.univ : Finset Ax).card - 1 = 23 by decide] at hh
  have ht : rowLimit 23 (extra F i) < 4*0.49*(a^2*(5/4)-a) :=
    row_margin (h.lower i) (h.upper i)
  have hp : 0 < a := by unfold a; linarith [h.lower i]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a^2 by positivity)
  linarith only [he,hh,ht]

end
end Leech24.Frame
