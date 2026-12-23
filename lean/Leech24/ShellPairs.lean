import Leech24.CodeFourier
import Leech24.LocalGeometry

/-!
# Lower bound for the first shell, I. Signed coordinate pairs
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

theorem inj_card {α β γ : Type*} [DecidableEq γ] (a : Finset α) (b : α → Finset β) (f : α → β → γ)
    (w : ℕ) (hw : ∀ i ∈ a, (b i).card = w)
    (hinj : ∀ i ∈ a, ∀ u ∈ b i, ∀ j ∈ a, ∀ v ∈ b j, f i u = f j v → i = j ∧ u = v) :
    (a.biUnion fun i => (b i).image (f i)).card = a.card*w := by
  have hh : Set.PairwiseDisjoint (↑a) (fun i => (b i).image (f i)) := by
    rw [Finset.pairwiseDisjoint_iff]
    rintro i hi j hj ⟨x,hx⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h₂
    exact (hinj i hi u hu j hj v hv he.symm).1
  rw [Finset.card_biUnion hh]
  have he i (hi : i ∈ a) : ((b i).image (f i)).card = w := by
    rw [← hw _ hi,Finset.card_image_iff]
    exact fun u hu v hv huv => (hinj i hi u hu i hi v hv huv).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul]

def signedPair (s t : Finset Ax) := mask s - (mask t + mask t)

theorem signed_norm (ht : t ⊆ s) : q (iv (signedPair s t)) = (s.card:ℝ) := by
  have he : signedPair s t = bits (word s) + (-mask t + -mask t) := by
    rw [← mask_supp (word s),supp_word,signedPair]; abel
  rw [he,iv_norm,← norm_rep,← signedHalf,signedHalf_norm (by rwa [supp_word]),wt_card,
    supp_word,Int.cast_natCast]

theorem signed_tot (s t : Finset Ax) :
    tot (signedPair s t) = (s.card:ℤ) - ((t.card:ℤ)+t.card) := by
  rw [signedPair,map_sub,map_add,tot_mask,tot_mask]

theorem signed_red (s t : Finset Ax) : red (signedPair s t) = word s := by
  rw [signedPair,map_sub,map_add,word]
  ext i
  simp only [Pi.sub_apply,Pi.add_apply]
  generalize red (mask t) i = k
  revert k; generalize red (mask s) i = l; revert l; decide

theorem mask_inj : Function.Injective mask :=
  by
    intro a b he
    simpa only [supp_word] using congrArg supp (show word a = word b from congrArg red he)

def pairsIn (w : Finset Ax) := (w.powersetCard 2).biUnion
  fun s : Finset Ax => s.powerset.image fun t => iv (signedPair s t)

def pairs := pairsIn Finset.univ

theorem pairsIn_card (w : Finset Ax) : (pairsIn w).card = w.card.choose 2 * 4 := by
  unfold pairsIn
  rw [inj_card (w.powersetCard 2) Finset.powerset (fun s t => iv (signedPair s t)) 4,Finset.card_powersetCard]
  · intro s hs
    rw [Finset.card_powerset,(Finset.mem_powersetCard.mp hs).2]; rfl
  intro s _ u _ t _ v _ he
  have hp := iv_injective he
  have hs : s = t := by
    have hh := congrArg red hp
    rw [signed_red,signed_red] at hh
    simpa using congrArg supp hh
  subst t
  rw [signedPair,signedPair,sub_right_inj] at hp
  exact ⟨rfl,mask_inj (funext fun i => by have := congrFun hp i; simp only [Pi.add_apply] at this; omega)⟩

theorem pairs_card : pairs.card = 1104 := by
  rw [pairs,pairsIn_card,Finset.card_univ,Fintype.card_fin]; decide

theorem pairs_mem {w : Finset Ax} (hx : x ∈ pairsIn w) :
    ∃ z, 2 ∣ tot z ∧ x = half 0 + iv z ∧ q x = 2 := by
  unfold pairsIn at hx
  obtain ⟨s,hs,ht⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,htu,rfl⟩ := Finset.mem_image.mp ht
  have hh := (Finset.mem_powersetCard.mp hs).2
  exact ⟨signedPair s t,by rw [signed_tot,hh]; omega,by rw [half_zero,zero_add],
    by rw [signed_norm (Finset.mem_powerset.mp htu),hh]; norm_num⟩

end Shell

end
end Leech24.Frame
