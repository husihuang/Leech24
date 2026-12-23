import Leech24.BinarySums

/-!
# The signed triangle property for short representatives
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]


structure Model (A G : Type*) [AddCommGroup A] [AddCommGroup G] where
  p : A →+ G
  ok : A → Prop
  nz : ∀ {x}, ok x → p x ≠ 0
  neg : ∀ {x}, ok x → ok (-x)
  uniq : ∀ {x y}, ok x → ok y → p x = p y → x = y ∨ x = -y
  triple : ∀ {x y z}, ok x → ok y → ok z → p x+p y = p z → ok (x-y) ∨ ok (x+y)
  halve : ∀ {x y : A}, x+x = y+y → x = y

namespace Model
variable (m : Model A G)
variable {x y z t u v a b : G} {r s w h k : A}


def S (x : G) := ∃ r, m.ok r ∧ m.p r = x

theorem s_ne (h : m.S x) : x ≠ 0 := by
  obtain ⟨r,hr,rfl⟩ := h
  exact m.nz hr

theorem project (hr : m.ok r) : m.S (m.p r) := ⟨r,hr,rfl⟩

theorem line (hr : m.ok r) (hs : m.ok s) (he : m.S (m.p r + m.p s)) :
    m.ok (r-s) ∨ m.ok (r+s) := by
  obtain ⟨w,hw,he⟩ := he
  exact m.triple hr hs hw he.symm

theorem orient [Binary G] (hr : m.ok r) (hy : m.S y) (he : m.S (m.p r + y)) :
    ∃ s, m.ok s ∧ m.p s = y ∧ m.ok (r-s) := by
  obtain ⟨s,hs,rfl⟩ := hy
  rcases m.line hr hs he with ha|ha
  · exact ⟨s,hs,rfl,ha⟩
  exact ⟨-s,m.neg hs,by simp,by simpa using ha⟩

theorem reverse (hr : m.ok (r-s)) : m.ok (s-r) := by simpa using m.neg hr

theorem twice_ne (hr : m.ok r) : r+r ≠ 0 := fun he =>
  m.nz hr (by rw [m.halve (he.trans (add_zero 0).symm),map_zero])

end Model

end
end Leech24.Short
