import Leech24.Quadruple

/-!
# The two Hadamard switches
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

def change (x : Quad V) : Quad V := ⟨x.a,-x.b,-x.c,-x.d⟩

def half (a b c d : V) := (1/2 : ℝ) • (a+b+c+d)

def E (x : Quad V) : Quad V :=
  ⟨half x.a x.b x.c x.d, half x.a x.b (-x.c) (-x.d),
   half x.a (-x.b) x.c (-x.d), half x.a (-x.b) (-x.c) x.d⟩

def O (x : Quad V) := E (change x)

omit [InnerProductSpace ℝ V] in
theorem Good.change (h : Good L x) : Good L x.change :=
  ⟨h.ab.neg_right, h.ac.neg_right, h.ad.neg_right,
    h.bc.neg_left.neg_right, h.bd.neg_left.neg_right, h.cd.neg_left.neg_right⟩

theorem Good.E (h : Good L x) : Good L x.E := by
  have hab : Bond L x.E.a x.E.b := Bond.of_both
    (by rw [show x.E.a + x.E.b = x.a+x.b by simp only [Quad.E, half]; module]; exact h.ab.plus)
    (by rw [show x.E.a - x.E.b = x.c+x.d by simp only [Quad.E, half]; module]; exact h.cd.plus)
  have hac : Bond L x.E.a x.E.c := Bond.of_both
    (by rw [show x.E.a + x.E.c = x.a+x.c by simp only [Quad.E, half]; module]; exact h.ac.plus)
    (by rw [show x.E.a - x.E.c = x.b+x.d by simp only [Quad.E, half]; module]; exact h.bd.plus)
  have had : Bond L x.E.a x.E.d := Bond.of_both
    (by rw [show x.E.a + x.E.d = x.a+x.d by simp only [Quad.E, half]; module]; exact h.ad.plus)
    (by rw [show x.E.a - x.E.d = x.b+x.c by simp only [Quad.E, half]; module]; exact h.bc.plus)
  have hbc : Bond L x.E.b x.E.c := Bond.of_both
    (by rw [show x.E.b + x.E.c = x.a-x.d by simp only [Quad.E, half]; module]; exact h.ad.minus)
    (by rw [show x.E.b - x.E.c = x.b-x.c by simp only [Quad.E, half]; module]; exact h.bc.minus)
  have hbd : Bond L x.E.b x.E.d := Bond.of_both
    (by rw [show x.E.b + x.E.d = x.a-x.c by simp only [Quad.E, half]; module]; exact h.ac.minus)
    (by rw [show x.E.b - x.E.d = x.b-x.d by simp only [Quad.E, half]; module]; exact h.bd.minus)
  have hcd : Bond L x.E.c x.E.d := Bond.of_both
    (by rw [show x.E.c + x.E.d = x.a-x.b by simp only [Quad.E, half]; module]; exact h.ab.minus)
    (by rw [show x.E.c - x.E.d = x.c-x.d by simp only [Quad.E, half]; module]; exact h.cd.minus)
  exact ⟨hab,hac,had,hbc,hbd,hcd⟩

theorem Good.O (h : Good L x) : Good L x.O := h.change.E

theorem E_E (x : Quad V) : x.E.E = x := by
  cases x
  simp only [E,half,Quad.mk.injEq]
  exact ⟨by module, by module, by module, by module⟩

theorem E_O (x : Quad V) : x.O.E = x.change := E_E x.change

omit [InnerProductSpace ℝ V] in
@[simp] theorem total_change (x : Quad V) : x.change.total = x.total := by
  simp only [total, change, delta_neg]

omit [InnerProductSpace ℝ V] in
@[simp] theorem deep_change (x : Quad V) : deep g x.change ↔ deep g x := by
  simp only [deep, change, delta_neg]

omit [InnerProductSpace ℝ V] in
@[simp] theorem positive_change (x : Quad V) : positive g x.change ↔ positive g x := by
  simp only [positive, change, delta_neg]

theorem delta_half (a b c d : V) :
    4 * δ (half a b c d) =
    δ a + δ b + δ c + δ d + cross a b + cross a c + cross a d +
      cross c d + cross b d + cross b c := by
  unfold δ half cross
  simp only [q_smul, q_add, inner_add_left]
  ring

theorem delta_Ea (x : Quad V) :
    4 * δ x.E.a = total x + cross x.a x.b + cross x.a x.c + cross x.a x.d
      + cross x.c x.d + cross x.b x.d + cross x.b x.c := by
  simp only [E, delta_half, total]

theorem delta_Eb (x : Quad V) :
    4 * δ x.E.b = total x + cross x.a x.b - cross x.a x.c - cross x.a x.d
      + cross x.c x.d - cross x.b x.d - cross x.b x.c := by
  simp only [E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

theorem delta_Ec (x : Quad V) :
    4 * δ x.E.c = total x - cross x.a x.b + cross x.a x.c - cross x.a x.d
      - cross x.c x.d + cross x.b x.d - cross x.b x.c := by
  simp only [E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

theorem delta_Ed (x : Quad V) :
    4 * δ x.E.d = total x - cross x.a x.b - cross x.a x.c + cross x.a x.d
      - cross x.c x.d - cross x.b x.d + cross x.b x.c := by
  simp only [E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

theorem delta_Oa (x : Quad V) :
    4 * δ x.O.a = total x - cross x.a x.b - cross x.a x.c - cross x.a x.d
      + cross x.c x.d + cross x.b x.d + cross x.b x.c := by
  simp only [O, change, E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

theorem delta_Ob (x : Quad V) :
    4 * δ x.O.b = total x - cross x.a x.b + cross x.a x.c + cross x.a x.d
      + cross x.c x.d - cross x.b x.d - cross x.b x.c := by
  simp only [O, change, E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

theorem delta_Oc (x : Quad V) :
    4 * δ x.O.c = total x + cross x.a x.b - cross x.a x.c + cross x.a x.d
      - cross x.c x.d + cross x.b x.d - cross x.b x.c := by
  simp only [O, change, E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

theorem delta_Od (x : Quad V) :
    4 * δ x.O.d = total x + cross x.a x.b + cross x.a x.c - cross x.a x.d
      - cross x.c x.d - cross x.b x.d + cross x.b x.c := by
  simp only [O, change, E, delta_half, total, delta_neg, cross, inner_neg_left, inner_neg_right]
  ring

@[simp] theorem total_E (x : Quad V) : x.E.total = x.total := by
  change δ x.E.a + δ x.E.b + δ x.E.c + δ x.E.d = x.total
  linarith only [delta_Ea x, delta_Eb x, delta_Ec x, delta_Ed x]

@[simp] theorem total_O (x : Quad V) : x.O.total = x.total := by
  rw [O, total_E, total_change]

end Quad

end
end Leech24.Switch
