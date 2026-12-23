import Leech24.Equation23

/-!
# Binary labels in Section 4.2
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


class Binary (G : Type*) [AddCommGroup G] : Prop where
  twice : ∀ x : G, x + x = 0

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {x y z t u v a b : G} {r s w h k : A}


@[simp] theorem xx (x : G) : x + x = 0 := Binary.twice x
@[simp] theorem neg (x : G) : -x = x := neg_eq_of_add_eq_zero_left (xx x)
@[simp] theorem sub (x y : G) : x - y = x+y := by rw [sub_eq_add_neg,neg]
@[simp] theorem left (x y : G) : x+(x+y) = y := by rw [← add_assoc,xx,zero_add]
@[simp] theorem right (x y : G) : x+y+y = x := by rw [add_assoc,xx,add_zero]
@[simp] theorem ext_left (x y : G) : x+(y+x) = y := by rw [add_comm y,left]
@[simp] theorem ext_right (x y : G) : x+y+x = y := by rw [add_comm x,right]
@[simp] theorem zero_iff : x+y = 0 ↔ x = y := by rw [← sub,sub_eq_zero]

@[simp] theorem pair_cancel (x y z : G) : x+y+(x+z) = y+z := by
  rw [add_add_add_comm,xx,zero_add]

theorem rotate : x+y = z ↔ x+z = y :=
  ⟨fun h => by rw [← h,left],fun h => by rw [← h,left]⟩

theorem pair_swap : x+y = z+t ↔ x+z = y+t := by
  rw [← sub_eq_zero,← sub_eq_zero (a := x+z),sub,sub,add_add_add_comm]

end
end Leech24.Short
