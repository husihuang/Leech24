import Leech24.TraceSupport

/-!
# Vanishing on every repeated label in the order-eight residual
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

open Function
variable [DecidableEq I] {s : Finset I}

theorem Reduced.contraction (hr : Reduced R) (hn : Fintype.card I = 8) (hs : s.card = 2) :
    contract R s = 0 := by
  have hj : Fintype.card ↥(sᶜ) = 6 := by rw [Fintype.card_coe,card_compl,hn,hs]
  apply Reduced.short _ (by omega)
  refine ⟨hr.1.contracts hs,fun d hd => ?_⟩
  rw [contract_entry]
  refine sum_eq_zero fun i _ => ?_
  have hl := hd.bound
  obtain ⟨j,hj',k,hk,hjk⟩ := one_lt_card.mp (show 1 < (labels d).card by omega)
  obtain ⟨m,hm,he⟩ : ∃ m ∈ labels d, i ≠ m := by
    by_cases h : i = j
    · exact ⟨k,hk,h ▸ hjk⟩
    exact ⟨j,hj',h⟩
  have ht : freq (fill s d i) m = 2 := by rw [fill_freq,if_neg he,hd _ hm,add_zero]
  by_contra hc
  have hw := hr.thick hn.le hc ht.ge
  omega

theorem Reduced.fill_zero (hr : Reduced R) (hn : Fintype.card I = 8) (hs : s.card = 2)
    (d : ↥(sᶜ) → Ax) (i : Ax) : entry R (fill s d i) = 0 := by
  by_contra hc
  have he := contract_entry R s d
  rw [hr.contraction hn hs,sum_eq_single i] at he
  · exact hc he.symm
  · exact fun j _ hji => by_contra fun h => hji (hr.only hn.le hs h hc)
  · simp

omit [DecidableEq I] in
theorem Reduced.oct (hr : Reduced R) (hn : Fintype.card I ≤ 8)
    (hc : entry R c ≠ 0) : Oct c := by
  rcases hr.1.sign hn hc with he|ho
  · have hn' : Fintype.card I = 8 := by
      by_contra ha
      exact hc (hr.vanish hn he (Or.inl (lt_of_le_of_ne hn ha)))
    obtain ⟨i,_,hi⟩ := he.heavy (fun h => hc (hr.2 _ h))
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (positions c i).card from
      le_trans (by decide : 2 ≤ 4) hi)
    let s : Finset I := {a,b}
    have hs : s ⊆ positions c i := insert_subset ha (singleton_subset_iff.mpr hb)
    have hs' : s.card = 2 := card_eq_two.mpr ⟨a,b,hab,rfl⟩
    have hx := fill_recovers s c i (fun a ha => mem_positions.mp (hs ha))
    exact (hc (hx ▸ hr.fill_zero hn' hs' (fun a => c a.val) i)).elim
  exact ho

end
end Leech24.Symmetry
