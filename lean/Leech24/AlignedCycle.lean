import Leech24.RowSum

/-!
# The fourth edge determines the class of the alternating sum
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

def cycle (V : AddSubgroup G) (r s w k : A) :=
  m.rect V (m.p r+m.p w) (m.p s+m.p w) (m.p r+m.p k) (m.p s+m.p k)

structure Aligned (V : AddSubgroup G) (r s w k : A) : Prop where
  a : m.p r+m.p w ∈ V
  b : m.p s+m.p w ∈ V
  c : m.p r+m.p k ∈ V
  d : m.p s+m.p k ∈ V
  first : m.ok (r-w)
  second : m.ok (s-w)
  third : m.ok (r-k)

theorem color_eq (hr : m.ok r) (hx : m.p r = x) (hv : x ∈ V) :
    m.paint V x = m.color V r := by subst x; exact m.paint_eq hr hv

theorem Aligned.cycle_eq {m : Model A G} (a : m.Aligned V r s w k) :
    m.cycle V r s w k = m.color V (s-k) + m.paint V (m.p s+m.p k) := by
  rw [cycle,rect,m.color_eq (m.reverse a.first) (by simp [add_comm] : m.p (w-r) = _) a.a,
    m.color_eq a.second (by simp) a.b,m.color_eq a.third (by simp) a.c,← map_add,← map_add,
    show w-r+(s-w)+(r-k) = s-k by abel]

theorem Aligned.minus {m : Model A G} (a : m.Aligned V r s w k) (he : m.ok (s-k)) :
    m.cycle V r s w k = 0 := by
  rw [a.cycle_eq,m.color_eq he (by simp) a.d,m.even_zero,map_sub,sub]
  exact a.d

theorem Aligned.plus {m : Model A G} (a : m.Aligned V r s w k) (he : m.ok (s+k)) :
    m.cycle V r s w k = m.color V s + m.color V s := by
  rw [a.cycle_eq,m.color_eq he (map_add _ _ _) a.d,← map_add,← map_add,
    show s-k+(s+k) = s+s by abel]

end Model

end
end Leech24.Short
