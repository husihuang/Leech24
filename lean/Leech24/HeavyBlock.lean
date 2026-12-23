import Leech24.RichBound

/-!
# A line forces a missing point in every translate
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

structure Base (V : AddSubgroup G) : Prop where
  four : Four V
  short : ∀ {t}, t ∈ V → t ≠ 0 → m.S t

theorem base_of_line (hx : m.S x) (hy : m.S y) (hz : m.S (x+y)) : m.Base (plane x y) := by
  refine ⟨plane_four (m.s_ne hx) (m.s_ne hy) (zero_iff.not.mp (m.s_ne hz)),?_⟩
  intro t ht hn
  rcases mem_plane.mp ht with rfl|rfl|rfl|rfl
  · contradiction
  · exact hx
  · exact hy
  exact hz

namespace Base
variable {m : Model A G}

theorem absent (h : m.Base V) (a : G) : ∃ t, t+a ∈ V ∧ ¬ m.S t := by
  by_contra! he
  obtain ⟨x,hx,y,hy,hx',hy',hxy⟩ := h.four.pair
  exact m.no_fano (h.short hx hx') (h.short hy hy') (he a (by simp))
    (h.short (V.add_mem hx hy) (zero_iff.not.mpr hxy)) (he (x+a) (by simpa using hx))
    (he (y+a) (by simpa using hy)) (he (x+y+a) (by simpa using V.add_mem hx hy))

theorem maximum (h : m.Base V) (a : G) : m.mass V a ≤ 3 := by
  obtain ⟨t,ht,hn⟩ := h.absent a
  have hi : m.hits V a ⊂ block V a := by
    refine ⟨Finset.filter_subset _ _,?_⟩
    exact fun he => hn (m.hit.mp (he (mem_block.mpr ht))).2
  have hc := Finset.card_lt_card hi
  rw [block_card,h.four] at hc
  exact Nat.le_of_lt_succ hc

end Base

def heavy (V : AddSubgroup G) (a : G) := a ∉ V ∧ 3 ≤ m.mass V a
end Model

end
end Leech24.Short
