import Leech24.SignedRelations

/-!
# The seven nonzero points of a binary three-space cannot all be short
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)

theorem impossible (hr : m.ok r) (hs : m.ok s) (hw : m.ok w)
    (hrs : m.ok (r+s)) (hrw : m.ok (r+w)) (hsw : m.S (m.p s+m.p w))
    (hh : m.S (m.p r+m.p s+m.p w)) : False := by
  have ht := m.triple_plus hr hs hw hrs hrw hsw hh
  have hs' : m.p (r+s)+m.p (r+w) = m.p s+m.p w := by simp
  have ht' : m.p (r+s+w)+m.p r = m.p s+m.p w := by
    rw [map_add,map_add,add_assoc (m.p r) (m.p s),ext_right]
  have hn : ¬ m.ok (r+s+(r+w)) := by
    intro h
    rcases m.line hs hw hsw with h₁|h₁
    · apply m.incompatible (m.nz hrs) (m.nz hrw) h
      rwa [show r+s-(r+w) = s-w by abel]
    · apply m.incompatible (m.nz ht) (m.nz hr)
      · rwa [show r+s+w+r = r+s+(r+w) by abel]
      · rwa [show r+s+w-r = s+w by abel]
  rcases m.line hrs hrw (hs'.symm ▸ hsw) with h₁|h₁
  · rcases m.line ht hr (ht'.symm ▸ hsw) with h₂|h₂
    · apply m.incompatible (m.nz hs) (m.nz hw)
      · rwa [show s+w = r+s+w-r by abel]
      · rwa [show s-w = r+s-(r+w) by abel]
    · exact hn (by rwa [show r+s+(r+w) = r+s+w+r by abel])
  exact hn h₁

theorem no_fano (hx : m.S x) (hy : m.S y) (hz : m.S z)
    (hxy : m.S (x+y)) (hxz : m.S (x+z)) (hyz : m.S (y+z))
    (ht : m.S (x+y+z)) : False := by
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨s,hs,rfl,hrs⟩ := m.orient hr hy hxy
  obtain ⟨w,hw,rfl,hrw⟩ := m.orient hr hz hxz
  exact m.impossible hr (m.neg hs) (m.neg hw) (by rwa [← sub_eq_add_neg])
    (by rwa [← sub_eq_add_neg]) (by simpa using hyz) (by simpa using ht)

end Model

end
end Leech24.Short
