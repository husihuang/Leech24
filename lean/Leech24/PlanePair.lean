import Leech24.PlanePoints

/-!
# Selecting two distinct nonzero offsets
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}
variable [Fintype G]

omit [AddCommGroup G] [Binary G] [Fintype G] in
theorem avoid_two {s : Finset G} (h : 3 ≤ s.card) (a b : G) :
    ∃ t ∈ s, t ≠ a ∧ t ≠ b := by
  by_contra! he
  have hi : s ⊆ {a,b} := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (he t ht)
  have hh := Finset.card_le_card hi
  have hu := Finset.card_insert_le a ({b} : Finset G)
  rw [Finset.card_singleton] at hu
  omega

omit [Binary G] in
theorem Four.pair (h : Four U) : ∃ u ∈ U, ∃ v ∈ U, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  have he : 3 ≤ (points U).card := by rw [h]; decide
  obtain ⟨u,hu,hu',_⟩ := avoid_two he 0 0
  obtain ⟨v,hv,hv',hvu⟩ := avoid_two he 0 u
  exact ⟨u,mem_points.mp hu,v,mem_points.mp hv,hu',hv',hvu.symm⟩

end
end Leech24.Short
