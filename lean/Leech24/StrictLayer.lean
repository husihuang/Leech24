import Leech24.ProfileDecisions

/-!
# A strict omission can be detected on a single layer
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

theorem strict_layer (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (keep : Choice → Prop) :
    selected p B h keep ⊂ through p B h (cutoff p) ↔
    ∃ s ≤ cutoff p,
      (selected p B h keep ∩ lifts p B h s).ncard < (lifts p B h s).ncard := by
  constructor
  · rintro ⟨_,hnot⟩
    obtain ⟨a,ha,hb⟩ := Set.not_subset.mp hnot
    obtain ⟨s,hs,hc⟩ := ha
    refine ⟨s,hs,Set.ncard_lt_ncard ⟨Set.inter_subset_right,fun hu => hb (hu hc).1⟩ ?_⟩
    exact (through_finite hp hr he hs h).subset fun _ hu => ⟨_,le_rfl,hu⟩
  rintro ⟨s,hs,hl⟩
  refine ⟨selected_subset hp hr he keep,fun hsub => ?_⟩
  have heq : selected p B h keep ∩ lifts p B h s = lifts p B h s :=
    Set.inter_eq_right.mpr fun _ hu => hsub ⟨_,hs,hu⟩
  exact hl.ne (congrArg Set.ncard heq)

theorem undercount {keep : Choice → Prop} {out : ℕ}
    (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (hc : Correct p B h keep out) :
    out = 2 ↔ ¬below p B h ∧ ∃ s ≤ cutoff p,
      (selected p B h keep ∩ lifts p B h s).ncard < (lifts p B h s).ncard := by
  rw [hc.2.2.1,strict_layer hp hr he]

end
end Leech24.Comparison
