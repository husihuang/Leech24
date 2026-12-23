import Leech24.DyadicGroup

/-!
# The two cosets modulo the half-codeword lattice
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space}
  {v x : Space}

theorem two_cosets (hN : ExactGrid N) (h₄ : Doubles N) (h₈ : NoEight N)
    (p : Projection grid N G) (hn : Nat.card G = 8192)
    (hv : v ∈ N) (ho : Four v) (hx : x ∈ N) :
    x+x ∈ grid ∨ x-v + (x-v) ∈ grid := by
  rcases h₈.order_cases p hn hx with h|h
  · exact Or.inl h
  · right
    rw [show x-v + (x-v) = x+x-(v+v) by abel]
    exact h₄.unique hN hx hv h ho

def twoList (g : G) : Bool × twoPart G → G :=
  fun t => if t.1 then g + t.2.val else t.2.val

theorem twoList_onto (hN : ExactGrid N) (h₄ : Doubles N) (h₈ : NoEight N)
    (p : Projection grid N G) (hn : Nat.card G = 8192)
    {v : N} (ho : Four v.val) : Function.Surjective (twoList (p.π v)) := by
  intro y
  obtain ⟨x,rfl⟩ := p.onto y
  have eq (w : N) : p.π w ∈ twoPart G ↔ w.val+w.val ∈ grid := by
    change p.π w + p.π w = 0 ↔ _
    rw [← map_add,p.kernel]; rfl
  rcases two_cosets hN h₄ h₈ p hn v.property ho x.property with h|h
  · exact ⟨(false,⟨p.π x,(eq x).mpr h⟩),rfl⟩
  · refine ⟨(true,⟨p.π (x-v),(eq (x-v)).mpr h⟩),?_⟩
    change p.π v + p.π (x-v) = p.π x
    rw [map_sub,add_sub_cancel]

theorem card_perfect (hN : ExactGrid N) (hd : DistanceEight N)
    (h₄ : Doubles N) (h₈ : NoEight N) (p : Projection grid N G) (hn : Nat.card G = 8192) :
    Nat.card (code N) = 4096 := by
  letI : Finite G := Nat.finite_of_card_ne_zero (by rw [hn]; decide)
  obtain ⟨x,hx,ho⟩ := h₈.four_exists p hN hd hn
  have he := Nat.card_le_card_of_surjective _
    (twoList_onto hN h₄ h₈ p hn (v := ⟨x,hx⟩) ho)
  rw [hn,Nat.card_prod,← hN.code_card p,show Nat.card Bool = 2 by simp] at he
  have hu := code_size hd
  omega

theorem doubled_one (h₄ : Doubles N) (hv : v ∈ N) (ho : Four v) :
    (1:Word) ∈ code N := by
  obtain ⟨z,hz⟩ := h₄ v hv ho
  exact ⟨z,hz ▸ N.add_mem hv hv⟩

theorem dyadic_min (hN : ExactGrid N) (hd : DistanceEight N)
    (h₈ : NoEight N) (p : Projection grid N G) (hn : Nat.card G = 8192)
    (hmin : ∀ x ∈ N, Four x → 2 ≤ q x) : MinSq (N : Set Space) 2 := by
  intro x hx hx'
  rcases h₈.order_cases p hn hx with h | h
  · exact half_min hN hd hx h hx'
  · exact hmin x hx h

end
end Leech24.Frame
