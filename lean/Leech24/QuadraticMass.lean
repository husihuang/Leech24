import Leech24.ModelDual

/-!
# Four translates of a nonempty binary quadratic level set
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {X : Type*} [AddCommGroup X]

theorem four_translates (f : X → ZMod 2) (B : X → X → ZMod 2)
    (ha : ∀ x u t, B (x+u) t = B x t + B u t)
    (hp : ∀ x t, f (x+t) = f x + f t + B x t) :
    ∃ u t, ∀ x, f x = 0 ∨ f (x+t) = 0 ∨ f (x+u) = 0 ∨ f (x+u+t) = 0 := by
  by_cases h : ∀ x, f x = 0
  · exact ⟨0,0,fun x => Or.inl (h x)⟩
  obtain ⟨t,ht⟩ := not_forall.mp h
  by_cases h : ∀ x, B x t = 0
  · refine ⟨0,t,fun x => ?_⟩
    rw [hp x t,h x]
    have he : ∀ a b : ZMod 2, b ≠ 0 → a = 0 ∨ a+b+0 = 0 := by decide
    exact (he _ _ ht).elim Or.inl (fun h' => Or.inr (Or.inl h'))
  obtain ⟨u,hu⟩ := not_forall.mp h
  refine ⟨u,t,fun x => ?_⟩
  rw [hp x t,hp (x+u) t,ha]
  exact (by decide : ∀ a b c d e : ZMod 2, e ≠ 0 →
    a = 0 ∨ a+b+c = 0 ∨ d = 0 ∨ d+b+(c+e) = 0) _ _ _ _ _ hu

theorem quadratic_mass [Fintype X] (f : X → ZMod 2) (B : X → X → ZMod 2)
    (ha : ∀ x u t, B (x+u) t = B x t + B u t)
    (hp : ∀ x t, f (x+t) = f x + f t + B x t) :
    Nat.card X ≤ 4 * (Finset.univ.filter (fun x => f x = 0)).card := by
  obtain ⟨u,t,h⟩ := four_translates f B ha hp
  let g (x : X) := if f x = 0 then 1 else 0
  have he (a : X) : (∑ x, g (x+a)) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight a) g
  have hl (x : X) : 1 ≤ g x + g (x+t) + g (x+u) + g (x+(u+t)) := by
    rw [← add_assoc x u t]
    unfold g
    rcases h x with h|h|h|h <;> rw [if_pos h] <;> omega
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hl x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    he t,he u,he (u+t),Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hh
  unfold g at hh
  simp only [Finset.sum_boole,Nat.cast_id] at hh
  rw [Nat.card_eq_fintype_card]
  omega

theorem meet_mod (c d : Word) : (meet c d : ZMod 2) = ∑ i, c i*d i := by
  simp [meet,dot,bits]

theorem meet_mod_add (c d e : Word) :
    (meet (c+d) e : ZMod 2) = (meet c e : ZMod 2) + (meet d e : ZMod 2) := by
  simp [meet_mod,add_mul,Finset.sum_add_distrib]

theorem meet_add_mod (c d e : Word) :
    (meet c (d+e) : ZMod 2) = (meet c d : ZMod 2) + (meet c e : ZMod 2) := by
  simp [meet_mod,mul_add,Finset.sum_add_distrib]

end
end Leech24.Frame
