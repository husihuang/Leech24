import Leech24.TensorTheorem

/-!
# Prescribing four coordinates with independently chosen signs
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Finset
open Matrix
open scoped Matrix
open Real (sqrt)
variable {i j l m : Ax} {x y : Space} {p : Fin 4 → Ax} {z : ZVec}
  {g : Aut} {s : ℝ}


theorem first_four (d : Fin 4 → ZMod 2) :
    ∃ c ∈ polynomialCode, ∀ i, c (seat 0 i) = d i := by
  let x : Block := Fin.append d (0 : Fin 8 → ZMod 2)
  refine ⟨gen x,by rw [polynomial_eq]; exact ⟨x,rfl⟩,?_⟩
  have he : left (gen x) = x := left_assemble _ _
  intro i
  have hi : seat 0 i = Fin.castAdd 12 (Fin.castAdd 8 i) :=
    (by decide : ∀ j : Fin 4, seat 0 j = Fin.castAdd 12 (Fin.castAdd 8 j)) i
  rw [hi]
  exact (congrFun he _).trans (Fin.append_left _ _ _)

theorem align (hp : Function.Injective p) (x : Space) (f : Fin 4 → ℝ)
    (hf : ∀ i, |x (p i)| = |f i|) :
    ∃ g : Aut, ∀ i, g.val x (seat 0 i) = f i := by
  obtain ⟨e,he,he'⟩ := transitive polynomial_golay polynomial_golay (by decide) p
    (seat 0) hp (seat_inj _)
  let d := fun i => if x (p i) = f i then (0 : ZMod 2) else 1
  obtain ⟨c,hc,hc'⟩ := first_four d
  refine ⟨⟨signIso c * axesIso e,group24.mul_mem (aut_of_sign hc) (aut_of_code he)⟩,fun i => ?_⟩
  change flip c (axesIso e x) (seat 0 i) = _
  rw [flip_at,hc',axes_at,← he' i,Equiv.symm_apply_apply]
  by_cases h : x (p i) = f i
  · simp [d,h]
  have hn := (abs_eq_abs.mp (hf i)).resolve_left h
  simp only [d,if_neg h,one_ne_zero,if_false,hn,neg_neg]

theorem U_first (x : Space) (i : Fin 4) :
    U x (seat 0 i) = (∑ j, x (seat 0 j))/2 - x (seat 0 i) := by
  change turn x _ = _
  rw [turn_apply,seat_sum,sum_eq_single 0]
  · have hh (j : Fin 4) : (coef (seat 0 i) (seat 0 j):ℝ)/2 * x (seat 0 j) =
        x (seat 0 j)/2 - if j=i then x (seat 0 i) else 0 := by
      by_cases he : j=i
      · subst j
        simp [coef]; ring
      have hn : seat 0 i ≠ seat 0 j := fun h => he ((seat_inj _ h).symm)
      simp [coef,hn,he]; ring
    simp only [hh,sum_sub_distrib,← sum_div,sum_ite_eq',mem_univ,if_true]
  · intro b _ hb
    simp [coef,hb.symm]
  simp

end
end Leech24.Symmetry
