import Leech24.IntrusionVectors

/-!
# The lengths and orthogonality of the three selected directions
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}

omit [NeZero r] in
theorem Compact.pairing (h : Compact r n) (hg : IsGram H.y) (a : Fin r) (i : Fin n) :
    q (longVec H a i) = 82 ∧ q (skewVec H a i) = 70 ∧
      ⟪longVec H a i,skewVec H a i⟫ = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,g₀,g₁,g₂,g₃⟩ := h.products.1 i
  have he (z : Space) : ⟪z,longVec H a i⟫ =
      5*⟪z,H.y a i⟫ + 9*⟪z,H.y a (i+1)⟫ + 9*⟪z,H.y a (i+2)⟫ + 5*⟪z,H.y a (i+3)⟫ := by
    simp only [longVec,inner_add_right,real_inner_smul_right]
  have hf (z : Space) : ⟪z,skewVec H a i⟫ =
      ⟪z,H.y a i⟫ - 3*⟪z,H.y a (i+1)⟫ + 3*⟪z,H.y a (i+2)⟫ - ⟪z,H.y a (i+3)⟫ := by
    simp only [skewVec,inner_add_right,inner_sub_right,real_inner_smul_right]
  rw [q,q,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he,hf,hf]
  norm_num [longProd hg,skewProd hg,h₀,h₁,h₂,h₃,g₀,g₁,g₂,g₃]

omit [NeZero r] in
theorem Compact.short (h : Compact r n) (hg : IsGram H.y) (a : Fin r) :
    crossVec H a ∈ Standard.Λ ∧ q (crossVec H a) = 4 := by
  refine ⟨diff_mem (H.site a 0) (H.site a 2),?_⟩
  rw [q,← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; unfold crossVec
  rw [inner_sub_right,crossProd hg,crossProd hg,if_pos rfl,if_pos rfl,
    h.products.2.2.1,h.products.2.2.2.1]
  norm_num

omit [NeZero r] in
theorem cross_perp (hg : IsGram H.y) (hab : a ≠ b) (i : Fin n) :
    ⟪longVec H a i,crossVec H b⟫ = 0 ∧ ⟪skewVec H a i,crossVec H b⟫ = 0 ∧
    ⟪crossVec H a,crossVec H b⟫ = 0 := by
  have he (v : Space) : ⟪v,crossVec H b⟫ = ⟪v,H.y b 0⟫ - ⟪v,H.y b 2⟫ := by
    rw [crossVec,inner_sub_right]
  simp [he,longProd hg,skewProd hg,crossProd hg,hab.symm]

omit [NeZero r] in
theorem Compact.site_bound (h : Compact r n) (hg : IsGram H.y) (a b : Fin r) (i j : Fin n) :
    25 * ⟪longVec H a i,H.y b j⟫ ≤ ⟪skewVec H a i,H.y b j⟫^2 := by
  rw [longProd hg,skewProd hg]
  split
  · exact_mod_cast h.products.2.1 i j
  norm_num

end
end Leech24.Intrusion
