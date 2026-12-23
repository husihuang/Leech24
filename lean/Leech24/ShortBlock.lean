import Leech24.Shortening

/-!
# Shortening on a proper support and complementing inside it
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



structure BlockWord (N : Submodule ℤ Space) (w : Word) : Prop where
  exact_grid : ExactGrid N
  distance : DistanceEight N
  big : 1024 ≤ Nat.card (code N)
  orth : Nat.card (code N) < 2048 → SelfOrth N
  mem : w ∈ code N
  nonzero : w ≠ 0
  proper : w ≠ 1

variable {N : Submodule ℤ Space} {w c : Word}

abbrev block (N : Submodule ℤ Space) (w : Word) := Short (code N) (supp w)

theorem BlockWord.short_mem (h : BlockWord N w) : w ∈ block N w :=
  mem_short.mpr ⟨h.mem,Finset.Subset.refl _⟩

def BlockWord.full (h : BlockWord N w) : block N w := ⟨w,h.short_mem⟩

theorem BlockWord.even_card (h : BlockWord N w) : 2 ∣ (supp w).card := by
  have he := h.exact_grid.even_wt h.mem
  rw [wt_card] at he
  omega

theorem BlockWord.sizes (h : BlockWord N w) :
    (supp w).card = 8 ∨ (supp w).card = 10 ∨ (supp w).card = 12 ∨
    (supp w).card = 14 ∨ (supp w).card = 16 ∨ (supp w).card = 18 ∨
    (supp w).card = 20 ∨ (supp w).card = 22 := by
  have he := h.even_card
  have hl := supp_size h.distance h.mem h.nonzero
  have hu : (supp w).card < 24 := by
    have ht := Finset.card_le_univ (supp w)
    have hs : (supp w).card ≠ Fintype.card Ax := fun hh =>
      h.proper (supp_inj ((Finset.eq_univ_of_card (s := supp w) hh).trans supp_one.symm))
    simp only [Ax,Fintype.card_fin] at *
    omega
  omega

theorem meet_subset (hs : supp c ⊆ supp w) : meet c w = wt c := by
  rw [meet_card,Finset.inter_eq_left.mpr hs,wt_card]

theorem wt_inside (hs : supp c ⊆ supp w) : wt (c+w) + wt c = wt w := by
  have he := wt_add c w
  rw [meet_subset hs] at he
  linarith

theorem BlockWord.short_gap (h : BlockWord N w) (x : block N w)
    (hz : x ≠ 0) (ho : x ≠ h.full) :
    8 ≤ wt x.val ∧ wt x.val ≤ (supp w).card - (8:ℤ) := by
  obtain ⟨hx,hs⟩ := mem_short.mp x.property
  have ht := h.distance _ ((code N).add_mem hx h.mem)
    (fun he => ho (Subtype.ext (add_inj_zero.mp he)))
  have he := wt_inside hs
  rw [wt_card w] at he
  exact ⟨h.distance _ hx (fun he => hz (Subtype.ext he)),by omega⟩

theorem BlockWord.short_small (h : BlockWord N w) (hk : (supp w).card < 16) :
    Nat.card (block N w) = 2 := by
  let f : Bool → block N w := fun b => if b then h.full else 0
  have he : Function.Bijective f := by
    constructor
    · have hn : h.full ≠ 0 := fun hh => h.nonzero (congrArg Subtype.val hh)
      rintro (_|_) (_|_) <;> simp [f,hn,Ne.symm hn]
    · intro x
      by_cases hz : x=0
      · exact ⟨false,hz.symm⟩
      by_cases ho : x=h.full
      · exact ⟨true,ho.symm⟩
      obtain ⟨h₁,h₂⟩ := h.short_gap x hz ho
      omega
  rw [← Nat.card_congr (Equiv.ofBijective f he)]
  simp

theorem blockSum_eq {s : Finset Ax} (hs : supp c ⊆ s) :
    blockSum s c = s.card - 2*(wt c:ℝ) := by
  have hh : ∑ i ∈ s, (bits c i:ℝ) = (wt c:ℝ) := by
    rw [wt,tot_eq,Int.cast_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have he : c i = 0 := by_contra fun hn => hi (hs (coord_supp.mpr hn))
    rw [bit_eq_zero.mpr he,Int.cast_zero]
  rw [blockSum]
  simp only [spin,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    mul_one,hh]

end
end Leech24.Frame
