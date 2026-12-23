import Leech24.HeavyBlock

/-!
# The unique missing point of a heavy translate
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)
variable [Fintype G]

structure Gap (V : AddSubgroup G) (x : G) : Prop where
  miss : ¬m.S x
  rest : ∀ {u}, u ∈ V → u ≠ 0 → m.S (x+u)

theorem Base.gap {m : Model A G} (h : m.Base V) (ha : m.heavy V a) :
    ∃ x, x+a ∈ V ∧ m.Gap V x := by
  obtain ⟨x,hx,hn⟩ := h.absent a
  have hc : (block V a \ m.hits V a).card = 1 := by
    rw [Finset.card_sdiff_of_subset (show m.hits V a ⊆ block V a from Finset.filter_subset _ _),block_card,h.four,
      show (m.hits V a).card = 3 from le_antisymm (h.maximum a) ha.2]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have he : x = z := Finset.mem_singleton.mp (hz ▸ (Finset.mem_sdiff.mpr
    ⟨mem_block.mpr hx,fun hi => hn (m.hit.mp hi).2⟩ : x ∈ block V a \ m.hits V a))
  subst z
  refine ⟨x,hx,hn,?_⟩
  intro u hu hn'
  by_contra he
  have hs : x+u ∈ block V a \ m.hits V a := Finset.mem_sdiff.mpr
    ⟨mem_block.mpr (by rw [add_right_comm]; exact V.add_mem hx hu),fun hi => he (m.hit.mp hi).2⟩
  rw [hz,Finset.mem_singleton] at hs
  exact hn' (add_left_cancel (hs.trans (add_zero x).symm))

end Model

end
end Leech24.Short
