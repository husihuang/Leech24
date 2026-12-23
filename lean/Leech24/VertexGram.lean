import Leech24.ConeIntegral

/-!
# The rescaled Gram matrix at a vertex, from pairwise squared lengths
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

def vScale (i j : Node) := 1-P.Y i j
def vGram (i j k : Node) :=
  1 + (Λ-1)*(P.Y i j+P.Y i k) + (1-2*Λ)*(P.Y i j*P.Y i k)
  - P.B j k * (1-P.Y i j) * (1-P.Y i k) +
  (if k = j then (1-P.Y i j)^2 else 0)

theorem vScale_eq {i j : Node} (h : i ≠ j) :
    P.vScale i j = (1+z (P.x i j))⁻¹ := by
  rw [vScale,P.Y_off h,Vertex.Y]
  have := scale_pos (P.nonneg i j)
  field_simp
  ring

theorem vScale_pos {i j : Node} (h : i ≠ j) : 0 < P.vScale i j := by
  rw [P.vScale_eq h]
  exact inv_pos.mpr (scale_pos (P.nonneg i j))

theorem vScale_length {i j : Node} (h : i ≠ j) :
    (C*(1+P.x i j))*P.vScale i j = 1+(Λ-1)*P.Y i j := by
  rw [vScale,P.Y_off h]
  have he := Vertex.Y_identity (P.nonneg i j)
  unfold z K β C shift at he
  unfold C Λ
  linear_combination -(20/17) * he

theorem vGram_length {i j k : Node} (hj : i ≠ j) (hk : i ≠ k) :
    P.vGram i j k =
      C * ((1+P.x i j) + (1+P.x i k) - (if k = j then 0 else 1+P.x j k)) *
      P.vScale i j * P.vScale i k := by
  have he : ∀ r s, 1+β (P.x r s) = C*(1+P.x r s) := by
    intros; unfold β C shift; ring
  have h₁ := P.vScale_length hj
  have h₂ := P.vScale_length hk
  unfold vScale at h₁ h₂
  rw [vGram,vScale,vScale]
  by_cases h : k = j
  · subst k
    rw [if_pos rfl,P.B_diag,if_pos rfl]
    linear_combination -2 * (1-P.Y i j)*h₁
  · rw [if_neg h,if_neg h,P.B_off (Ne.symm h)]
    linear_combination -(1-P.Y i k)*h₁ - (1-P.Y i j)*h₂ -
      (1-P.Y i j)*(1-P.Y i k)*(he j k)

theorem vGram_diag (i : Node) :
    ∑ j ∈ others i, P.vGram i j j =
      2*(24+(Λ-2)*P.S i+(1-Λ)*sqSum (P.Y i)) := by
  have he j : P.vGram i j j = 2 + (2*(Λ-2))*P.Y i j + (2*(1-Λ))*P.Y i j^2 := by
    rw [vGram,P.B_diag,if_pos rfl]; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    card_others,nsmul_eq_mul,Nat.cast_ofNat]
  simp only [sum_others,P.Y_diag,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sub_zero,S,sqSum]
  ring

theorem vGram_sum (i : Node) :
    ∑ j ∈ others i, ∑ k ∈ others i, P.vGram i j k =
      24^2 + (Λ-1)*(48*P.S i) + (1-2*Λ)*P.S i^2 - P.crossB i +
      (24-2*P.S i+sqSum (P.Y i)) := by
  have hs : ∑ j ∈ others i, P.Y i j = P.S i := by rw [sum_others,P.Y_diag,sub_zero]; rfl
  have ht : ∑ j ∈ others i, P.Y i j ^ 2 = sqSum (P.Y i) := by
    rw [sum_others,P.Y_diag]; simp [sqSum]
  have hd : (∑ j ∈ others i, ∑ k ∈ others i, if k = j then (1-P.Y i j)^2 else 0) =
      24 - 2*P.S i + sqSum (P.Y i) := by
    have hv j (hj : j ∈ others i) :
        (∑ k ∈ others i, if k = j then (1-P.Y i j)^2 else 0) =
        1-2*P.Y i j+P.Y i j ^ 2 := by rw [Finset.sum_ite_eq',if_pos hj]; ring
    rw [Finset.sum_congr rfl hv,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hs,ht,Finset.sum_const,card_others,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  unfold vGram
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hd,hs,
    Finset.sum_const,card_others,nsmul_eq_mul,Nat.cast_ofNat,← Finset.sum_mul]
  unfold crossB
  ring

end Diagram

end
end Leech24.Angle
