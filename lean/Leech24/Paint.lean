import Leech24.LiftColors
import Leech24.PlanePoints

/-!
# A sign invariant associated with each block of four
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

def paint (V : AddSubgroup G) (x : G) : m.Residue V :=
  if h : m.S x then m.color V h.choose else 0

theorem paint_eq (hr : m.ok r) (hx : m.p r ∈ V) :
    m.paint V (m.p r) = m.color V r := by
  rw [paint,dif_pos (m.project hr)]
  obtain ⟨hc,he⟩ := (m.project hr).choose_spec
  rcases m.uniq hc hr he with h|h
  · rw [h]
  rw [h,map_neg,neg_eq_of_add_eq_zero_left (m.even_zero.mpr hx)]

theorem paint_twice (hx : x ∈ V) : m.paint V x + m.paint V x = 0 := by
  by_cases h : m.S x
  · obtain ⟨r,hr,rfl⟩ := h
    rw [m.paint_eq hr hx]; exact m.even_zero.mpr hx
  simp [paint,h]

variable [Fintype G]

def row (U : AddSubgroup G) (x : G) := ∑ t ∈ points U, m.paint (extend U x) (x+t)

theorem row_shift (hu : u ∈ U) (x : G) :
    m.row U x = ∑ t ∈ points U, m.paint (extend U x) (x+u+t) := by
  apply Finset.sum_bij' (fun t _ => u+t) (fun t _ => u+t)
  · intro t ht; exact mem_points.mpr (U.add_mem hu (mem_points.mp ht))
  · intro t ht; exact mem_points.mpr (U.add_mem hu (mem_points.mp ht))
  · intro t _; simp
  · intro t _; simp
  intro t _
  rw [add_assoc, left]

end Model

end
end Leech24.Short
