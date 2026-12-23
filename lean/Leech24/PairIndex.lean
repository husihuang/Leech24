import Leech24.InvariantTensor

/-!
# Indexing each pair of equal coordinates by a label and a Boolean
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

def Compatible (c : I → Ax) (e : ↥(labels c) × Bool ≃ I) :=
  ∀ k t, c (e (k,t)) = k.val

theorem Paired.index (hc : Paired c) : ∃ e, Compatible c e := by
  let u (k : ↥(labels c)) : Bool ≃ ↥(positions c k.val) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_bool,Fintype.card_coe]; exact (hc _ k.property).symm)
  let f (x : ↥(labels c) × Bool) := (u x.1 x.2).val
  have he (k : ↥(labels c)) (t : Bool) : c (f (k,t)) = k.val :=
    mem_positions.mp (u k t).property
  have hi : Function.Injective f := by
    rintro ⟨k,t⟩ ⟨l,w⟩ h
    have hh := congrArg c h
    rw [he,he] at hh
    obtain rfl := Subtype.ext hh
    have hl := (u k).injective (Subtype.ext h : u k t = u k w)
    rw [hl]
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,hc.bound]⟩
  exact ⟨Equiv.ofBijective _ hb,he⟩

theorem Compatible.matching {e : ↥(labels c) × Bool ≃ I} (he : Compatible c e)
    (hd : ∀ k, d (e (k,false)) = d (e (k,true))) : Finer c d := by
  intro a b
  obtain ⟨⟨k,u⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨l,v⟩,rfl⟩ := e.surjective b
  rw [he,he]
  intro h
  obtain rfl := Subtype.ext h
  cases u <;> cases v
  · rfl
  · exact hd k
  · exact (hd k).symm
  rfl

end
end Leech24.Symmetry
