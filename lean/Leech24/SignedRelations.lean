import Leech24.ShortModel

/-!
# Consistency of three signed short sums
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)

theorem incompatible (hr : m.p r ≠ 0) (hs : m.p s ≠ 0)
    (hp : m.ok (r+s)) (hn : m.ok (r-s)) : False := by
  rcases m.uniq hp hn (by simp) with h|h
  · apply hs
    have he : s+s = 0+0 := by
      calc
        s+s = r+s-(r-s) := by abel
        _ = 0+0 := by rw [h]; abel
    rw [m.halve he,map_zero]
  · apply hr
    have he : r+r = 0+0 := by
      calc
        r+r = r+s+(r-s) := by abel
        _ = 0+0 := by rw [h]; abel
    rw [m.halve he,map_zero]

theorem triple_plus (hr : m.ok r) (hs : m.ok s) (hw : m.ok w)
    (hrs : m.ok (r+s)) (hrw : m.ok (r+w)) (hsw : m.S (m.p s+m.p w))
    (hh : m.S (m.p r+m.p s+m.p w)) : m.ok (r+s+w) := by
  have hn : m.p (s-w) ≠ 0 := by simpa using m.s_ne hsw
  rcases m.line hrs hw (by simpa using hh) with h|h
  · rcases m.line hrw hs (by rw [map_add,add_right_comm]; exact hh) with h'|h'
    · exact False.elim (m.incompatible (m.nz hr) hn
        (by rw [show r+(s-w) = r+s-w by abel]; exact h)
        (by rw [show r-(s-w) = r+w-s by abel]; exact h'))
    · rwa [add_right_comm]
  exact h

end Model

end
end Leech24.Short
