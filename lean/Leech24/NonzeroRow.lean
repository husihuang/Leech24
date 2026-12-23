import Leech24.NoCompleteGrid

/-!
# The internal blocks force a nonzero class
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

theorem row_ne (h : Four U) (hx : m.Full U x) (hy : m.Full U y) (hz : m.Full U z)
    (he : y+z+x ∈ U) : m.row U x ≠ 0 := by
  intro hc
  obtain ⟨r,hr,hr'⟩ := hy.base
  obtain ⟨w,hw,hw',hrw⟩ := m.orient hr hz.base (by rw [hr']; exact hx he)
  have he' : m.p r+m.p w+x ∈ U := by rwa [hr',hw']
  have hold : m.p r ∉ extend U x := by
    rw [hr',mem_extend]
    rintro (ht|ht)
    · exact hy.outside ht
    apply hz.outside
    rw [add_right_comm] at he
    exact (mem_shift ht).mp he
  have left (i : U) : ∃ s, m.ok s ∧ m.p s = y+i.val ∧ m.ok (w-s) := by
    apply m.orient hw (hy (by simp))
    rw [hw']
    apply hx
    rw [← add_assoc,add_right_comm,add_comm z y]
    exact U.add_mem he i.property
  have right (j : U) : ∃ k, m.ok k ∧ m.p k = z+j.val ∧ m.ok (r-k) := by
    apply m.orient hr (hz (by simp))
    rw [hr']
    apply hx
    rw [← add_assoc,add_right_comm]
    exact U.add_mem he j.property
  choose l hl hl' hwl using left
  choose n hn hn' hrn using right
  apply m.impossible_grid h l n hl' hn'
  intro i j
  exact m.complete h hx hc he' (by rw [hr',hl',Short.left]; exact i.property)
    (by rw [hw',hn',Short.left]; exact j.property) hold hrw (m.reverse (hwl i)) (hrn j)
      hr hw (hl i) (hn j)

end Model

end
end Leech24.Short
