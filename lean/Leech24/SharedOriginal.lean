import Leech24.EquationH6

/-!
# The shared and original weights agree at squared covering radius two
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {L E : Submodule ℤ Space} {v w x y : Space}

variable [DiscreteTopology L]

theorem picked_upper (hc : CoversSq (L : Set Space) 2) (hx : x ∈ L) : q (pick L x) ≤ 8 := by
  obtain ⟨v,hv,ht⟩ := parity_covers hc hx 0
  rw [zero_sub,q_neg] at ht
  exact ((pick_min hx).2 _ hv).trans (by norm_num at ht;exact ht)

theorem tied_eight (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hx : x ∈ L) : tied L x = shell8 L x := by
  ext y
  constructor
  · exact fun h => ⟨h.1,h.2.trans_le (picked_upper hc hx)⟩
  rintro ⟨hy,hq⟩
  refine ⟨hy,?_⟩
  rcases (picked_upper hc hx).eq_or_lt with he|he
  · exact le_antisymm (hq.trans_eq he.symm) ((pick_min hx).2 _ hy)
  have hh : y ∈ pair (pick L x) := (short_shell hm (pick_min hx).1 he).1 ▸
    (show y ∈ shell8 L x from ⟨hy,hq⟩)
  rcases hh with h|h
  · exact congrArg q h
  rw [show y = -pick L x from h,q_neg]

theorem shared_original (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (hx : x ∈ L) : shared L x = weight (q x) := by
  by_cases hz : SameClass L x 0
  · rw [shared_zero hz,zero_class_weight hm hz]
  have hn : x ≠ 0 := by rintro rfl;exact hz (SameClass.refl _)
  have ht := tied_eight hm hc hx
  have hp : x ∈ paritySet L x := ⟨hx,SameClass.refl x⟩
  rw [shared_on hp hz,ht,multiplicity,ht]
  rcases lt_trichotomy (q x) 8 with h|h|h
  · rw [if_pos (show x ∈ shell8 L x from ⟨hp,h.le⟩)]
    have he : Nat.card (↥(lines (shell8 L x))) = 1 := by
      have ht' := tied_size hz
      rw [multiplicity,ht] at ht'
      have hn' : Nat.card (↥(shell8 L x)) = 2 := by
        rw [(short_shell hm hp h).1]
        exact Set.ncard_pair (ne_neg hn)
      omega
    simp [he,weight,hn,h]
  · have hu : ∀ y ∈ paritySet L x, 8 ≤ q y := by
      intro y hy
      have hy' := (show x ∈ tied L x by rw [ht];exact ⟨hp,h.le⟩).2
      exact h.ge.trans (hy'.trans_le ((pick_min hx).2 _ hy))
    rw [if_pos (show x ∈ shell8 L x from ⟨hp,h.le⟩),(long_counts hm hc hx hu).1]
    norm_num [weight,h,Space,Ax]
  rw [if_neg (fun hx' => h.not_ge hx'.2)]
  norm_num [weight,h.ne',not_lt.mpr h.le]

end
end Leech24.Selection
