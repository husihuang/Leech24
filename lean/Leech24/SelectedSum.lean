import Leech24.ChooseLine

/-!
# The selected weight on a class and on every intermediate lattice
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Tiling Tiling.Near
variable {L E : Submodule ℤ Space} {v w x y : Space} {i j : Node}

variable [DiscreteTopology L]

theorem class_sum (hv : v ∈ L) (hn : ¬ SameClass L v 0) :
    HasSum (fun u : paritySet L v => mark L u.val) 2 := by
  have hp := (pick_min hv).1
  have hne : pick L v ≠ 0 := by
    intro he
    exact hn (he ▸ hp.2)
  have hpair (x) (h : x ∈ pair (pick L v)) : x ∈ paritySet L v := by
    rcases h with h|h
    · rwa [h]
    · rw [show x = -pick L v from h]
      exact ⟨L.neg_mem hp.1,hp.2.neg hp.1⟩
  have hn' : Nat.card (↥(pair (pick L v))) = 2 := Set.ncard_pair (ne_neg hne)
  letI := (show (pair (pick L v)).Finite by unfold pair; exact Set.toFinite _).fintype
  let g : pair (pick L v) → paritySet L v := fun x => ⟨x.val,hpair _ x.property⟩
  have hi : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun a : paritySet L v => a.val) h)
  rw [← hi.hasSum_iff]
  · have hh := hasSum_fintype (fun _ : pair (pick L v) => (1:ℝ))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,hn'] at hh
    norm_num at hh
    apply hh.congr_fun
    intro u
    exact (mark_pair (hpair _ u.property).2 hn).trans (if_pos u.property)
  · intro u h
    exact (mark_pair u.property.2 hn).trans (if_neg (fun he => h ⟨⟨_,he⟩,rfl⟩))

variable {X : Type*} [AddCommGroup X]

theorem weight_rows (p : Projection (twice L) E X) (h₂ : E ≤ L)
    (x : X) :
    HasSum (fun z : twice L => mark L (z.val + p.rep x))
      (if x = 0 then (0 : ℝ) else 2) := by
  have hv := h₂ (p.rep_mem x)
  have ht : SameClass L (p.rep x) 0 ↔ x = 0 := by
    rw [same_zero]
    change (p.sectionMap x).val ∈ twice L ↔ _
    rw [← p.kernel, p.project_section]
  by_cases hx : x = 0
  · rw [if_pos hx]
    apply hasSum_zero.congr_fun
    intro z
    have hz : SameClass L (z.val + p.rep x) (p.rep x) :=
      same_iff.mpr (by rw [add_sub_cancel_right]; exact z.property)
    exact mark_zero (hz.trans (ht.mpr hx))
  · rw [if_neg hx]
    have h := (translateClass hv).hasSum_iff.mpr (class_sum hv (mt ht.mp hx))
    exact h.congr_fun fun _ => rfl

theorem weight_quotient [Fintype X] (p : Projection (twice L) E X) (h₂ : E ≤ L) :
    HasSum (fun v : E => mark L v.val) (2 * ((Fintype.card X : ℝ) - 1)) := by
  let s (x : X) := if x = 0 then (0 : ℝ) else 2
  have hr : HasSum (fun v : E => mark L v.val) (∑ x, s x) := by
    rw [← Complex.hasSum_ofReal, Complex.ofReal_sum]
    exact p.transversal.sum (f := fun v => (mark L v : ℂ)) (s := fun x => (s x : ℂ))
      (fun x => Complex.hasSum_ofReal.mpr (weight_rows p h₂ x))
  have he (x : X) : s x = 2 - if x = 0 then 2 else 0 := by
    unfold s
    split <;> simp
  have ht : ∑ x, s x = 2 * ((Fintype.card X : ℝ) - 1) := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
    ring
  rw [← ht]
  exact hr

theorem equation1 [IsZLattice ℝ L]
    (h₁ : twice L ≤ E) (h₂ : E ≤ L) {j : ℕ} (hj : j ≤ 24)
    (hindex : E.toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ j) :
    HasSum (fun v : E => mark L v.val) (2 * ((2 : ℝ) ^ (24 - j) - 1)) := by
  have hcard : Nat.card (Projection.Quot (twice L) E) = 2 ^ (24 - j) := by
    have ht := intermediate_index h₁ h₂ hindex (by simpa [Space,Ax] using hj)
    rw [show finrank ℝ Space = 24 by simp [Space,Ax]] at ht
    exact ht
  letI : Finite (Projection.Quot (twice L) E) :=
    Nat.finite_of_card_ne_zero (hcard.symm ▸ pow_ne_zero (24-j) (by decide : (2 : ℕ) ≠ 0))
  letI : Fintype (Projection.Quot (twice L) E) := Fintype.ofFinite _
  have hs := weight_quotient (Projection.canonical h₁) h₂
  rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs

theorem full_weight [IsZLattice ℝ L] :
    HasSum (fun v : L => mark L v.val) 33554430 := by
  have hs := equation1 (twice_le L) le_rfl (j := 0) (by decide) (by simp)
  norm_num at hs
  exact hs


end
end Leech24.Selection
