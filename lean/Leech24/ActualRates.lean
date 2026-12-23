import Leech24.ActualCounts

/-!
# The distribution associated with any subcode
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {p : ℤ} {g : Space}
  {r : ZVec} {D : Parts} {σ : Finset Ax} {C : BCode} {t : ℕ}

def ShortMode (C : BCode) (D : Parts) (t : ℕ) :=
  t = 0 ∨ (t = (effective C).card ∧ effective C ⊆ D.B)

theorem OddData.rate (h : OddData N F p g r)
    (he : Oriented p r (D.labels p) σ) (hC : C ≤ code N)
    (ht : ShortMode C D t) (a : Rate) (ha : a.valid p) :
    ∑ c : C, a.tariff ⟨p,D.sizes,t⟩ (toKind D σ hC c) ≤ a.ceiling p := by
  cases a with
  | cap k s => exact h.cap he hC t k s ha Finset.univ
  | split j =>
    simp only [Rate.tariff,Rate.ceiling,toKind,Finset.sum_neg_distrib,neg_nonpos]
    exact triple_positive C D j
  | whole j =>
    simp only [Rate.tariff,Rate.ceiling,toKind,D.weights_sum,Finset.sum_neg_distrib,neg_nonpos]
    exact whole_positive C j
  | inside u v j =>
    by_cases hh : t = 0
    · simp [Rate.tariff,Rate.ceiling,hh]
    simp only [Rate.tariff,Rate.ceiling,toKind,D.weights_sum,if_neg (show (effective C).card ≠ 0 by rwa [← (Or.resolve_left ht hh).1]),
      Finset.sum_neg_distrib,neg_nonpos,(Or.resolve_left ht hh).1]
    exact inside_positive h.grid h.orth hC σ u v j
  | bal a =>
    by_cases hh : t = 0
    · simp [Rate.tariff,Rate.ceiling,hh]
    simp only [Rate.tariff,Rate.ceiling,toKind,D.weights_sum,if_neg (show (effective C).card ≠ 0 by rwa [← (Or.resolve_left ht hh).1]),
      ← Finset.mul_sum,(Or.resolve_left ht hh).1,effective_balance,mul_zero,le_refl]

theorem short_within (D : Parts) {t : ℕ} (ht : ShortMode C D t) (p : ℤ) (c : C) :
    bitsWithin (D.weights c.val) (Scheme.lengths ⟨p,D.sizes,t⟩) := by
  by_cases hh : t=0
  · simp only [Scheme.lengths,if_pos hh]
    exact ⟨width_bound _ _,width_bound _ _,width_bound _ _⟩
  obtain ⟨h₁,h₂⟩ := Or.resolve_left ht hh
  have hs := supp_effective c
  have he := hs.trans h₂
  have ha : width c.val D.A = 0 := width_zero.mpr (D.ab.symm.mono_left he)
  have hc : width c.val D.C = 0 :=
    width_zero.mpr (D.abc.mono_left (he.trans Finset.subset_union_right))
  have hb : width c.val D.B ≤ t := by
    rw [width,Finset.inter_eq_left.mpr he,h₁]
    exact Finset.card_le_card hs
  simp only [Scheme.lengths,if_neg hh,bitsWithin,Parts.weights,ha,hc,hb,le_refl,and_self]

theorem OddData.column (h : OddData N F p g r) (D : Parts) (σ : Finset Ax)
    (hC : C ≤ code N) (ht : ShortMode C D t) (c : C) (hc : c ≠ 0) :
    nontrivialKind ⟨p,D.sizes,t⟩ (toKind D σ hC c) := by
  have hm := h.dist _ (hC c.property) (fun hz => hc (Subtype.ext hz))
  have hw := h.grid.even_wt (hC c.property)
  rw [wt_card] at hm hw
  refine ⟨short_within D ht p c,?_,?_,?_⟩
  · exact (bitH_cases σ (Submodule.inclusion hC c)).elim (fun a => a.le.trans (by decide))
      (fun a => a.le)
  · rw [toKind]; change 8 ≤ size3 (D.weights c.val)
    rw [D.weights_sum]; omega
  · rw [toKind]; change 2 ∣ size3 (D.weights c.val)
    rw [D.weights_sum]; omega

theorem OddData.inconsistent (h : OddData N F p g r)
    (he : Oriented p r (D.labels p) σ) (hC : C ≤ code N)
    (ht : ShortMode C D t) {B : ℕ} (hb : B ≤ Nat.card C)
    (hx : Excluded ⟨p,D.sizes,t⟩ B) : False := by
  rw [Nat.card_eq_fintype_card] at hb
  exact no_distribution (X := C)
    ⟨toKind D σ hC,toKind_zero h.grid D σ hC,hb,h.column D σ hC ht,h.single he t,
      h.pair he hC t,h.rate he hC ht⟩ hx

end
end Leech24.Frame
