import Leech24.Overlap

/-!
# Strict overlap estimates and the two slack identities of Appendix H.4
-/
namespace Leech24.Switch.Quad
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Here X,Y,Z are the three signed inner products after reversing the
overall sign in the triangle test. The first bound is the selected row. -/
theorem equation4 {g s a b c X Y Z : ℝ}
    (ht : a+b+c-s+4*g ≤ X+Y+Z) (hx : X ≤ b+c) (hy : Y ≤ a+c) (hz : Z ≤ a+b) :
    4*g-s-a ≤ X ∧ 4*g-s-b ≤ Y ∧ 4*g-s-c ≤ Z := by
  constructor
  · linarith
  constructor <;> linarith

theorem equation5 {g s a b c d : ℝ} (hs : s ≤ b) (hs' : s ≤ c) (ht : a+b+c+d < 8*g) :
    0 < 8*g-(a+b+c+d) ∧ 8*g-(a+b+c+d) ≤ (4*g-s-a)+(4*g-s-d) := by
  constructor <;> linarith

def remainder (g s : ℝ) (a b c : V) :=
  |cross a b| + |cross a c| + |cross b c| - (δ a+δ b+δ c) + s - 4*g

def deficit (a b : V) := δ a + δ b - |cross a b|

def otherThree (a b c : V) := deficit a b + deficit a c + deficit b c

/-- In the units of the paper g = 1. These equalities also hold for
the unscaled deviations. The common depth r is −δ(x.E.a). -/
theorem equation_H7 (x : Quad V) (ho : obtuse x) (s g : ℝ) :
    let r := -δ x.E.a
    8*(r-2*g) =
      remainder g s x.a x.b x.c + remainder g s x.a x.b x.d +
      remainder g s x.a x.c x.d + remainder g s x.b x.c x.d +
      (x.total - 4*s) ∧
    4*(δ x.O.a+g) = 4*(δ x.a-g) + 2*(8*g-x.total) + 4*(r-2*g) +
      2*otherThree x.b x.c x.d ∧
    4*(δ x.O.b+g) = 4*(δ x.b-g) + 2*(8*g-x.total) + 4*(r-2*g) +
      2*otherThree x.a x.c x.d ∧
    4*(δ x.O.c+g) = 4*(δ x.c-g) + 2*(8*g-x.total) + 4*(r-2*g) +
      2*otherThree x.a x.b x.d ∧
    4*(δ x.O.d+g) = 4*(δ x.d-g) + 2*(8*g-x.total) + 4*(r-2*g) +
      2*otherThree x.a x.b x.c := by
  obtain ⟨a,b,c,d,e,f⟩ := ho
  simp only [remainder,otherThree,deficit,abs_of_neg a,abs_of_neg b,abs_of_neg c,
    abs_of_neg d,abs_of_neg e,abs_of_neg f]
  have h₀ := delta_Ea x
  have h₁ := delta_Oa x
  have h₂ := delta_Ob x
  have h₃ := delta_Oc x
  have h₄ := delta_Od x
  unfold total at h₀ h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,h₄]

end
end Leech24.Switch.Quad
