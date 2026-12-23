import Leech24.ShortCount

/-!
# Exactly two short representatives per short label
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

def emit (z : {x // m.S x} × Bool) : {r // m.ok r} :=
  if z.2 then ⟨z.1.property.choose,z.1.property.choose_spec.1⟩
  else ⟨-z.1.property.choose,m.neg z.1.property.choose_spec.1⟩

theorem emit_label (z : {x // m.S x} × Bool) : m.p (m.emit z).val = z.1.val := by
  unfold emit
  split <;> simp only [map_neg,Short.neg,z.1.property.choose_spec.2]

theorem emit_bijective : Function.Bijective m.emit := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    have hxy : x = y := Subtype.ext (by change (x,i).1.val = (y,j).1.val; rw [← m.emit_label (x,i),← m.emit_label (y,j),he])
    subst y
    have hh : -x.property.choose ≠ x.property.choose := by
      intro h
      exact m.twice_ne x.property.choose_spec.1 (by nth_rw 1 [← h]; rw [neg_add_cancel])
    have ht := congrArg Subtype.val he
    cases i <;> cases j <;> first | rfl | exact False.elim (hh ht) | exact False.elim (hh ht.symm)
  · rintro ⟨r,hr⟩
    let x : {x // m.S x} := ⟨m.p r,m.project hr⟩
    rcases m.uniq hr x.property.choose_spec.1 x.property.choose_spec.2.symm with h|h
    · exact ⟨(x,true),Subtype.ext h.symm⟩
    exact ⟨(x,false),Subtype.ext h.symm⟩

def sign_pair : ({x // m.S x} × Bool) ≃ {r // m.ok r} := Equiv.ofBijective _ m.emit_bijective

end Model

end
end Leech24.Short
