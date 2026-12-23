import Leech24.NoMixedOctad
import Leech24.BlockExpansion

/-!
# Strict refinement eliminates every component containing a pair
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

def Reduced (R : Mult I) := Stable R ∧ ∀ c, Paired c → entry R c = 0
def Small (c : I → Ax) := Fintype.card I < 8 ∨ ∃ a, freq c (c a) = 2

theorem Small.congr (hs : Small c) (h : Same c d) : Small d := by
  rcases hs with h'|⟨a,ha⟩
  · exact Or.inl h'
  exact Or.inr ⟨a,(h.freq_eq a).symm.trans ha⟩

theorem Small.finer (h : Small c) (hf : Finer d c) (hd : Doubled d) : Small d := by
  rcases h with h|⟨a,ha⟩
  · exact Or.inl h
  right
  refine ⟨a,le_antisymm ?_ (hd.min (in_labels _ _))⟩
  rw [← ha]
  exact card_le_card (fun b hb => mem_positions.mpr (hf _ _ (mem_positions.mp hb)))

theorem Reduced.next (hr : Reduced R) (hn : Fintype.card I ≤ 8)
    (hc : entry R c ≠ 0) (he : Doubled c) (hs : Small c) :
    ∃ d, entry R d ≠ 0 ∧ Doubled d ∧ Small d ∧ (labels c).card < (labels d).card := by
  have ht : (labels c).card*2 < Fintype.card I :=
    lt_of_not_ge fun h => hc (hr.2 _ (he.paired h))
  have hle : (labels c).card ≤ 5 := by omega
  obtain ⟨d,hcd,hd⟩ := separate c hle
  have hd' : entry R d ≠ 0 := (hr.1.same hle hcd) ▸ hc
  have he' : Doubled d := by
    intro i hi
    obtain ⟨a,rfl⟩ := mem_labels.mp hi
    rw [← hcd.freq_eq]
    exact he _ (in_labels _ _)
  have hs' := hs.congr hcd
  rw [hcd.card] at ht ⊢
  obtain ⟨p,hp,hv⟩ := hr.1.split_nonzero hn ht hd'
  have hdv := hd.finer p
  have hw : Doubled (refineBy d p) := by
    rcases hr.1.sign hn hv with h|h
    · exact h
    rcases hs' with hl|⟨a,ha⟩
    · exact (hl.ne h.order).elim
    exact (no_mixed_octad hd he' (fun h => hd' (hr.2 _ h)) (in_labels _ a) ha h).elim
  exact ⟨_,hv,hw,hs'.finer hdv hw,lt_of_not_ge (fun h => hp (hdv.same h))⟩

theorem Reduced.vanish (hr : Reduced R) (hn : Fintype.card I ≤ 8)
    (he : Doubled c) (hs : Small c) : entry R c = 0 := by
  by_contra hv
  let good := univ.filter (fun d => entry R d ≠ 0 ∧ Doubled d ∧ Small d)
  have hx (d) : d ∈ good ↔ entry R d ≠ 0 ∧ Doubled d ∧ Small d := by simp [good]
  obtain ⟨d,hd,hm⟩ := exists_max_image good (fun d => (labels d).card)
    ⟨c,(hx c).mpr ⟨hv,he,hs⟩⟩
  obtain ⟨ha,hb,hj⟩ := (hx d).mp hd
  obtain ⟨f,hf,hg,hi,hl⟩ := hr.next hn ha hb hj
  exact hl.not_ge (hm f ((hx _).mpr ⟨hf,hg,hi⟩))

theorem Reduced.short (hr : Reduced R) (hn : Fintype.card I < 8) : R = 0 := by
  apply entries_zero
  intro c
  by_contra hc
  rcases hr.1.sign hn.le hc with he|ho
  · exact hc (hr.vanish hn.le he (Or.inl hn))
  exact hn.ne ho.order

end
end Leech24.Symmetry
