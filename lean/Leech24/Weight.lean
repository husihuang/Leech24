import Leech24.BinaryClasses

/-!
# The exact parity weight, equations (1) and (23)

The unbounded lattice sums are statements about HasSum. Defining the
weight at zero to be zero allows both the zero parity class and the
origin to be treated without a supplementary subtraction.
-/
namespace Leech24
noncomputable section
open Module
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L E : Submodule ℤ V} [DiscreteTopology L]
variable {X : Type*} [AddCommGroup X]

theorem weight_rows (p : Projection (twice L) E X) (h₂ : E ≤ L)
    (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (x : X) :
    HasSum (fun z : twice L => weight (q (z.val + p.rep x)))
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
    exact zero_class_weight hm (hz.trans (ht.mpr hx))
  · rw [if_neg hx]
    have h := (translateClass hv).hasSum_iff.mpr (class_sum hd hm hc hv (mt ht.mp hx))
    exact h.congr_fun fun _ => rfl

theorem weight_quotient [Fintype X] (p : Projection (twice L) E X) (h₂ : E ≤ L)
    (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2) :
    HasSum (fun v : E => weight (q v.val)) (2 * ((Fintype.card X : ℝ) - 1)) := by
  let s (x : X) := if x = 0 then (0 : ℝ) else 2
  have hr : HasSum (fun v : E => weight (q v.val)) (∑ x, s x) := by
    rw [← Complex.hasSum_ofReal, Complex.ofReal_sum]
    exact p.transversal.sum (f := fun v => (weight (q v) : ℂ)) (s := fun x => (s x : ℂ))
      (fun x => Complex.hasSum_ofReal.mpr (weight_rows p h₂ hd hm hc x))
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

theorem equation1 [IsZLattice ℝ L] (hd : finrank ℝ V = 24)
    (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (h₁ : twice L ≤ E) (h₂ : E ≤ L) {j : ℕ} (hj : j ≤ 24)
    (hindex : E.toAddSubgroup.relIndex L.toAddSubgroup = 2 ^ j) :
    HasSum (fun v : E => weight (q v.val)) (2 * ((2 : ℝ) ^ (24 - j) - 1)) := by
  have hcard : Nat.card (Projection.Quot (twice L) E) = 2 ^ (24 - j) := by
    have ht := intermediate_index h₁ h₂ hindex (by omega)
    rw [hd] at ht
    exact ht
  letI : Finite (Projection.Quot (twice L) E) :=
    Nat.finite_of_card_ne_zero (hcard.symm ▸ pow_ne_zero (24-j) (by decide : (2 : ℕ) ≠ 0))
  letI : Fintype (Projection.Quot (twice L) E) := Fintype.ofFinite _
  have hs := weight_quotient (Projection.canonical h₁) h₂ hd hm hc
  rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs

theorem full_weight [IsZLattice ℝ L] (hd : finrank ℝ V = 24)
    (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2) :
    HasSum (fun v : L => weight (q v.val)) 33554430 := by
  have hs := equation1 hd hm hc (twice_le L) le_rfl (j := 0) (by decide) (by simp)
  norm_num at hs
  exact hs

end
end Leech24
