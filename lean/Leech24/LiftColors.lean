import Leech24.BinarySpan
import Leech24.ShortModel

/-!
# Reducing the lifts modulo twice a preimage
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

def liftTwice (V : AddSubgroup G) : AddSubgroup A where
  carrier := {t | ∃ r, m.p r ∈ V ∧ t = r+r}
  zero_mem' := ⟨0,by rw [map_zero]; exact V.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩
    exact ⟨r+s,by rw [map_add]; exact V.add_mem hr hs,by rw [add_add_add_comm]⟩
  neg_mem' := by
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨-r,by simpa using hr,by rw [neg_add]⟩

abbrev Residue (V : AddSubgroup G) := A ⧸ m.liftTwice V

def color (V : AddSubgroup G) : A →+ m.Residue V := QuotientAddGroup.mk' _

theorem even_zero : m.color V r + m.color V r = 0 ↔ m.p r ∈ V := by
  rw [← map_add]
  refine (QuotientAddGroup.eq_zero_iff (r+r)).trans ?_
  constructor
  · rintro ⟨u,hu,he⟩
    rwa [m.halve he]
  exact fun hr => ⟨r,hr,rfl⟩

theorem even_same : m.color V r + m.color V r = m.color V s + m.color V s ↔
    m.p r + m.p s ∈ V := by
  rw [← sub_eq_zero,show m.color V r+m.color V r-(m.color V s+m.color V s) =
    m.color V (r-s)+m.color V (r-s) by rw [map_sub]; abel,m.even_zero,map_sub,sub]

end Model

end
end Leech24.Short
