import Leech24.InvariantTensor

/-!
# The sign selection rule through order eight
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

def Oct (c : I → Ax) := Function.Injective c ∧ Marked polynomialCode (labels c)

theorem Oct.order (h : Oct c) : Fintype.card I = 8 :=
  (labels_injective.mp h.1).symm.trans h.2.eight

theorem code_single (hn : Fintype.card I ≤ 8) (ho : ¬Oct c) (hi : i ∈ labels c) :
    ∃ v ∈ polynomialCode, supp v ∩ labels c = {i} := by
  apply polynomial_golay.extend (singleton_subset_iff.mpr hi)
  intro v hv hs
  by_cases hz : v = 0
  · simp [hz]
  have h := polynomial_golay.eight_le hv hz
  have he := eq_of_subset_of_card_le hs ((label_bound c).trans (hn.trans h))
  rw [he] at h
  have hh := label_bound c
  have hm : word (labels c) ∈ polynomialCode := by rwa [← he,word_supp]
  exact (ho ⟨labels_injective.mpr (by omega),polynomial_golay,hm,by omega⟩).elim

theorem Stable.sign (hr : Stable R) (hn : Fintype.card I ≤ 8)
    (hc : entry R c ≠ 0) : Doubled c ∨ Oct c := by
  by_cases ho : Oct c
  · exact Or.inr ho
  left
  intro i hi
  obtain ⟨v,hv,h⟩ := code_single hn ho hi
  let s (a : I) : ℝ := if c a = i then -1 else 1
  have step (a : I) : signIso v (basisVec (c a)) = s a • basisVec (c a) := by
    have hm : c a ∈ supp v ∩ labels c ↔ c a = i := by rw [h,mem_singleton]
    rw [mem_inter,and_iff_left (in_labels c a),coord_supp] at hm
    rw [sign_basis]
    by_cases hx : c a = i
    · rw [if_neg (hm.mpr hx)]
      simp [s,hx]
    have he := not_ne_iff.mp (mt hm.mp hx)
    simp [s,hx,he]
  have eq := hr _ (aut_of_sign hv) (fun a => basisVec (c a))
  simp only [step] at eq
  rw [R.map_smul_univ s (fun a => basisVec (c a)),smul_eq_mul] at eq
  have he : (∏ a, s a) = 1 := mul_right_cancel₀ hc (eq.trans (one_mul _).symm)
  rw [show (∏ a, s a) = (-1:ℝ)^freq c i from by
    simp [s,prod_ite,freq,positions]] at he
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp he

end
end Leech24.Symmetry
