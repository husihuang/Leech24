import Leech24.LiftMass

/-!
# Transfer of the internal class to two other blocks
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

theorem mass_compare (h : Four U) (hf : m.Full U x)
    (hy : m.Full U y) (hz : m.Full U z) (hi : y+z+x ∈ U)
    (he : a+b+x ∈ U) (ha : 3 ≤ m.mass U a) (hb : 2 ≤ m.mass U b) :
    a+y ∈ extend U x := by
  have hn := m.row_ne h hf hy hz hi
  obtain ⟨s,hs,hs'⟩ := m.mass_lift h hf hn he ha hb
  obtain ⟨r,hr,hr'⟩ := m.mass_lift h hf hn hi (by rw [hy.mass h]; decide) (by rw [hz.mass h]; decide)
  have hc := m.even_same.mp (hs'.symm.trans hr')
  have he' : m.p s+a+(m.p r+y) ∈ extend U x := Or.inl (U.add_mem hs hr)
  rw [add_add_add_comm,mem_shift hc] at he'
  exact he'

structure Rich (U V : AddSubgroup G) : Prop where
  left : Four U
  right : Four V
  empty : ∀ {x}, x ∈ U → ¬ m.S x
  full : ∀ {x}, x ∈ V → x ≠ 0 → m.Full U x

end Model

def inside (U V : AddSubgroup G) (a : G) := ∃ y ∈ V, a+y ∈ U

namespace Model.Rich
variable [Fintype G] {m : Model A G}

theorem force (h : m.Rich U V) (hx : x ∈ V) (hx' : x ≠ 0)
    (he : a+b+x ∈ U) (ha : 3 ≤ m.mass U a) (hb : 2 ≤ m.mass U b) :
    inside U V a := by
  obtain ⟨y,hy,hy',hyx⟩ := avoid_two (s := points V) (by rw [h.right]; decide) 0 x
  rw [mem_points] at hy
  have hf : m.Full U x := h.full hx hx'
  have hg : m.Full U y := h.full hy hy'
  have hk : m.Full U (y+x) := h.full (V.add_mem hy hx) (zero_iff.not.mpr hyx)
  have hl := m.mass_compare h.left hf hg hk (by rw [Short.left,xx]; exact U.zero_mem) he ha hb
  rcases mem_extend.mp hl with hc|hc
  · exact ⟨y,hy,hc⟩
  exact ⟨y+x,V.add_mem hy hx,by rwa [← add_assoc]⟩

theorem outside (h : m.Rich U V) (ht : ¬ inside U V t) (ha : a ∈ V) (hb : b ∈ V)
    (hne : a ≠ b) (hma : 3 ≤ m.mass U (t+a)) : m.mass U (t+b) ≤ 1 := by
  by_contra! hmb
  obtain ⟨y,hy,huy⟩ := h.force (V.add_mem ha hb) (zero_iff.not.mpr hne)
    (by rw [pair_cancel,xx]; exact U.zero_mem) hma hmb
  exact ht ⟨a+y,V.add_mem ha hy,by rwa [← add_assoc]⟩

end Model.Rich

end
end Leech24.Short
