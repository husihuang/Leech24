import Leech24.RadiusTests

/-!
# The parity class of the 24 coordinate diameters
-/
namespace Leech24.Ties
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Packing Real
open scoped InnerProductSpace
variable {x y : Space} {i j : Ax} {r : ℕ} {η : ℝ} {K : Submodule ℝ Space}
  {P : Space ≃L[ℝ] Space}

def v (i : Ax) := axisHole i + axisHole i

def root (i j : Ax) := axisHole i - axisHole j

theorem axis_q (i : Ax) : q (axisHole i) = 2 := by simpa using axis_touch i

theorem axis_cross (h : i ≠ j) : ⟪axisHole i,axisHole j⟫ = 0 := by
  simp only [axisHole,real_inner_smul_left,real_inner_smul_right,basis_orth h,mul_zero]

theorem root_q (h : i ≠ j) : q (root i j) = 4 := by
  rw [root,q_sub,axis_q,axis_q,axis_cross h]
  norm_num

theorem root_mem (i j : Ax) : root i j ∈ Λ := by
  change root i j ∈ (Λ : Set Space)
  rw [standard_set,root,axisHole,axisHole,← smul_sub]
  apply (model_iff _ _).mp
  refine Or.inl ⟨0,polynomialCode.zero_mem,unitZ i - unitZ j,?_,?_⟩
  · rw [map_sub,tot_unitZ,tot_unitZ];decide
  rw [half_zero,zero_add,map_sub];rfl

theorem v_mem (i : Ax) : v i ∈ Λ := by
  change v i ∈ (Λ : Set Space)
  rw [standard_set,v,axisHole,← smul_add]
  apply (model_iff _ _).mp
  refine Or.inl ⟨0,polynomialCode.zero_mem,unitZ i + unitZ i,?_,?_⟩
  · rw [map_add,tot_unitZ];decide
  rw [half_zero,zero_add,map_add];rfl

theorem v_q (i : Ax) : q (v i) = 8 := by
  rw [v,q_double,axis_q];norm_num

theorem v_class (i j : Ax) : SameClass Λ (v i) (v j) :=
  ⟨root i j,root_mem i j,by unfold v root;abel⟩

theorem lower (h : SameClass Λ (v i) x) : 8 ≤ q x := by
  obtain ⟨z,hz,he⟩ := h
  have hx : x = (axisHole i - z)+(axisHole i - z) := by
    rw [← sub_sub_cancel (v i) x,he,v];abel
  rw [hx,q_double]
  linarith only [standard_hole i z hz]

theorem coordinates (hx : x ∈ paritySet Λ (v 0)) (hq : q x = 8) :
    ∃ i, x = v i ∨ x = -v i := by
  by_contra! hn
  have ht (i : Ax) : ⟪x,v i⟫ = 0 :=
    threshold_orthogonal standard_min (v_mem i) (hx.2.symm.trans (v_class 0 i))
      (hn i).1 (hn i).2 hq (v_q i)
  have he : x = 0 := by
    ext i
    have hi : ⟪x,basisVec i⟫ = x i := by simp [coords_inner,basis_at,mul_ite]
    have hh := ht i
    rw [v,inner_add_right,axisHole,real_inner_smul_right,hi] at hh
    have h₀ : √2 * x i = 0 := by linarith only [hh]
    exact (mul_eq_zero.mp h₀).resolve_left (by positivity)
  rw [he,q_zero] at hq
  norm_num at hq

theorem outside (hx : x ∈ paritySet Λ (v 0))
    (h : ¬∃ i, x = v i ∨ x = -v i) : 10 ≤ q x := by
  have hh := (lower hx.2).lt_of_ne (fun he => h (coordinates hx he.symm))
  obtain ⟨k,hk⟩ := standard_even x hx.1
  have ht : (4:ℝ) < k := by linarith
  have hu : (5:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt (show 4 < k by exact_mod_cast ht)
  linarith only [hu,hk]

theorem v_lines {i j : Ax} (h : v i = v j ∨ v i = -v j) : i = j := by
  by_contra hn
  have ht : ⟪v i,v j⟫ = 0 := by simp [v,inner_add_left,inner_add_right,axis_cross hn]
  have hs : ⟪v j,v j⟫ = 8 := (real_inner_self_eq_norm_sq _).trans (v_q _)
  rcases h with h|h
  · rw [h,hs] at ht;norm_num at ht
  rw [h,inner_neg_left,hs] at ht;norm_num at ht

end
end Leech24.Ties
