import Leech24.BinarySums

/-!
# Extending a binary subspace by one generator
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}

def extend (U : AddSubgroup G) (x : G) : AddSubgroup G where
  carrier := {t | t ∈ U ∨ t+x ∈ U}
  zero_mem' := Or.inl U.zero_mem
  neg_mem' := by intro t ht; rw [neg]; exact ht
  add_mem' := by
    rintro s t (hs|hs) (ht|ht)
    · exact Or.inl (U.add_mem hs ht)
    · exact Or.inr (by rw [add_assoc]; exact U.add_mem hs ht)
    · exact Or.inr (by rw [add_right_comm]; exact U.add_mem hs ht)
    · have hh := U.add_mem hs ht
      rw [add_add_add_comm,xx,add_zero] at hh
      exact Or.inl hh

theorem mem_extend : t ∈ extend U x ↔ t ∈ U ∨ t+x ∈ U := Iff.rfl

theorem extend_incl (U : AddSubgroup G) (x : G) : U ≤ extend U x := fun _ ht => Or.inl ht

theorem shift_mem (hx : x ∈ U) : y+x ∈ U ↔ y ∈ U :=
  ⟨fun h => by simpa using U.add_mem h hx,fun h => U.add_mem h hx⟩

theorem mem_shift (hx : x ∈ U) : x+y ∈ U ↔ y ∈ U := by rw [add_comm,shift_mem hx]

theorem avoid (U : AddSubgroup G) (x y : G) (h : y ∈ U) (hx : x ∉ U) :
    x+y ∉ U := (shift_mem h).not.mpr hx

def plane (x y : G) := extend (extend ⊥ x) y
theorem mem_plane : t ∈ plane x y ↔ t = 0 ∨ t = x ∨ t = y ∨ t = x+y := by
  simp only [plane,mem_extend,AddSubgroup.mem_bot,zero_iff]
  rw [add_comm t y,rotate,add_comm y x]
  grind

end
end Leech24.Short
