import Leech24.ExteriorSyndrome

/-!
# Parity extension of a binary family of diameter two
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {ι : Type*} [Fintype ι] {s : Finset Ax} {p : Ax}

theorem simplex_independent (v : ι → Space) (hd : ∀ i, ⟪v i,v i⟫ = 2)
    (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫ = 1) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hh (i : ι) : (∑ j, g j) + g i = 0 := by
    have he (j) : ⟪g j • v j,v i⟫ = g j + if j=i then g i else 0 := by
      rw [real_inner_smul_left]
      split
      next h => rw [h,hd]; ring
      next h => rw [ho j i h]; ring
    have hz : ⟪∑ j, g j • v j,v i⟫ = 0 := by rw [hg,inner_zero_left]
    simpa only [sum_inner,he,Finset.sum_add_distrib,Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i)] using hz
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_const_zero,← add_one_mul] at ht
  have he := (mul_eq_zero.mp ht).resolve_left (by positivity)
  intro i
  linarith [hh i]

def binaryPoint (s : Finset Ax) (p : Ax) (c : Word) :=
  iv (bits (trim s c)) + (2 - (width c s:ℝ)) • basisVec p

theorem binary_inner (hp : p ∉ s) (c d : Word) :
    ⟪binaryPoint s p c,binaryPoint s p d⟫ =
      (meet (trim s c) (trim s d):ℝ) + (2-(width c s:ℝ))*(2-(width d s:ℝ)) := by
  have hz (a : Word) : (iv (bits (trim s a))) p = 0 := by
    rw [iv_at,bit_eq_zero.mpr (by simp [trim,hp]),Int.cast_zero]
  rw [binaryPoint,binaryPoint,inner_add_left,inner_add_right,inner_add_right,
    bits_inner,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right,coord_right,coord_left,hz,hz,
    show ⟪basisVec p,basisVec p⟫ = 1 by rw [coord_right,basis_at,if_pos rfl]]
  ring

theorem binary_mem (s : Finset Ax) (p : Ax) (c : Word) :
    binaryPoint s p c ∈ Submodule.span ℝ (↑((insert p s).image basisVec) : Set Space) := by
  unfold binaryPoint
  rw [← sum_axes]
  refine Submodule.add_mem _ (Submodule.sum_mem _ (fun i hi => ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self p s))))
  rw [trim_supp] at hi
  exact Submodule.subset_span (Finset.mem_image_of_mem _
    (Finset.mem_insert_of_mem (Finset.mem_inter.mp hi).2))

theorem binary_diag (hp : p ∉ s) (c : Word) (hc : 1 ≤ width c s ∧ width c s ≤ 2) :
    ⟪binaryPoint s p c,binaryPoint s p c⟫ = 2 := by
  rw [binary_inner hp,bits_self,wt_card,trim_weight]
  rcases (show width c s = 1 ∨ width c s = 2 by omega) with h|h <;> norm_num [h]

theorem binary_off (hp : p ∉ s) (c d : Word)
    (hc : 1 ≤ width c s ∧ width c s ≤ 2) (hd : 1 ≤ width d s ∧ width d s ≤ 2)
    (he : 1 ≤ width (c+d) s ∧ width (c+d) s ≤ 2) :
    ⟪binaryPoint s p c,binaryPoint s p d⟫ = 1 := by
  have h := wt_add (trim s c) (trim s d)
  rw [← trim_add,wt_card,wt_card,wt_card,trim_weight,trim_weight,trim_weight] at h
  rw [binary_inner hp]
  by_cases hu : width c s = 1 ∧ width d s = 1
  · have hm : meet (trim s c) (trim s d) = 0 := by omega
    norm_num [hm,hu.1,hu.2]
  · have hm : meet (trim s c) (trim s d) = 1 := by omega
    rcases (show width c s = 2 ∨ width d s = 2 by omega) with hv|hv <;> norm_num [hm,hv]

theorem binary_diameter (hp : p ∉ s) (c : ι → Word)
    (hd : ∀ i, 1 ≤ width (c i) s ∧ width (c i) s ≤ 2)
    (ho : ∀ i j, i ≠ j → 1 ≤ width (c i+c j) s ∧ width (c i+c j) s ≤ 2) :
    Fintype.card ι ≤ s.card + 1 := by
  let v := fun i => binaryPoint s p (c i)
  let t := (insert p s).image basisVec
  have hi := simplex_independent v (fun i => binary_diag hp _ (hd i))
    (fun i j hn => binary_off hp _ _ (hd i) (hd j) (ho _ _ hn))
  have he : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (t : Set Space) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact binary_mem _ _ _
  have hh := (Submodule.finrank_mono he).trans (finrank_span_le_card (R := ℝ) (t : Set Space))
  rw [finrank_span_eq_card hi,Finset.toFinset_coe] at hh
  exact hh.trans (Finset.card_image_le.trans (Finset.card_insert_le _ _))

end
end Leech24.Frame
