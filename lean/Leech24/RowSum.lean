import Leech24.Paint

/-!
# The two possible rectangular sums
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

def rect (V : AddSubgroup G) (a b c d : G) :=
  m.paint V a + m.paint V b + m.paint V c + m.paint V d

theorem row_rect (h : Four U) (ha : a+x ∈ U)
    (hu : u ∈ U) (hv : v ∈ U) (hu' : u ≠ 0) (hv' : v ≠ 0) (he : u ≠ v) :
    m.rect (extend U x) a (a+u) (a+v) (a+u+v) = m.row U x := by
  have hn : u+v ≠ 0 := zero_iff.not.mpr he
  rw [m.row_shift ha x,h.identify hu hv hu' hv' he,ext_left]
  simp [rect,Finset.sum_insert,hu',hv',he,hu'.symm,hv'.symm,hn.symm,add_assoc]

omit [Fintype G] in
theorem zero_rect (ha : a ∈ V) (hu : u ∈ V) :
    m.rect V a (a+u) (a+u) (a+u+u) = 0 := by
  rw [rect,right a u,add_assoc (m.paint V a),m.paint_twice (V.add_mem ha hu),add_zero,m.paint_twice ha]

end Model

end
end Leech24.Short
