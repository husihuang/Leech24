import Leech24.MixedMeans
import Leech24.OctadMoves

/-!
# The mixed moment example for every weight-sixteen polynomial codeword
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

def Conclusion (C : BCode) (O : Finset Ax) (ℓ i : Ax) : Prop :=
  ∃ h : Data C O ℓ i,
    h.N = h.Γ ⊔ Submodule.span ℤ {g O i} ∧
    ExactGrid h.N ∧ code h.N = C ∧
    grid.toAddSubgroup.relIndex h.N.toAddSubgroup = 8192 ∧
    MinSq (h.Γ : Set Space) 2 ∧ MinSq (h.N : Set Space) (5/4) ∧
    g O i ∈ h.N ∧ q (g O i) = 5/4 ∧ g O i ≠ 0 ∧ q (g O i) < 2 ∧
    Nat.card (OnX C O) = 32 ∧
    (∀ w : OnX C O,
      {x | Legal i ℓ O w.val x ∧ q x ≤ 5/4} = {lift O i ℓ w.val} ∧
      lift O i ℓ w.val ∈ h.N ∧ q (lift O i ℓ w.val) = 5/4 ∧
      lift O i ℓ w.val ℓ = spin w.val ℓ/4 ∧ lift O i ℓ w.val i = spin w.val ℓ/2) ∧
    average (OnX C O) (fun w => lift O i ℓ w.val ℓ) = 0 ∧
    average (OnX C O) (fun w => lift O i ℓ w.val i) = 0 ∧
    average (OnX C O) (fun w => lift O i ℓ w.val ℓ * lift O i ℓ w.val i) = 1/8

theorem correlation (h : Data C O ℓ i) : Conclusion C O ℓ i := by
  have hg : g O i ≠ 0 := by
    intro hz
    have hh := h.g_sq
    rw [hz] at hh
    norm_num [q] at hh
  exact ⟨h,h.generated,h.exact_grid,h.recovered,h.order,gamma_min _ _,h.ordinary,
    h.g_mem,h.g_sq,hg,by rw [h.g_sq];norm_num,h.outside_card,fun w =>
      ⟨h.nearest w,h.legal_mem w.property.1 (h.legal w.property.1),h.lift_norm w,
        h.left_coord w,h.right_coord w⟩,h.moments⟩

theorem mixed_moment {W : Word} (hw : W ∈ polynomialCode) (ht : wt W = 16)
    (hl : ℓ ∈ supp W) (hi : i ∉ supp W) :
    Conclusion polynomialCode (supp W)ᶜ ℓ i := by
  apply correlation
  refine ⟨⟨polynomial_golay,?_,?_⟩,by simpa using hl,mem_compl.mpr hi⟩
  · rw [word_compl,word_supp]
    exact polynomialCode.add_mem polynomial_golay.one hw
  rw [wt_card] at ht
  rw [card_compl]
  simp only [Ax,Fintype.card_fin] at *
  omega

theorem witness : Conclusion polynomialCode baseOctad 2 0 := by
  apply correlation
  exact ⟨home_octad,by decide +kernel,by decide +kernel⟩

end
end Leech24.Mixed
