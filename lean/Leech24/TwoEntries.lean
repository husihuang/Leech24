import Leech24.OctadSlots

/-!
# Isolating the opposite ordered completions in a bilinear expansion
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Function
variable [DecidableEq I] {s : Finset I}

theorem two_terms (f : Ax → Ax → ℝ) (he : i ≠ j)
    (hf : ∀ k l, f k l ≠ 0 → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    ∑ k, ∑ l, f k l = f i j + f j i := by
  rw [← sum_subset (subset_univ ({i,j} : Finset Ax)),sum_pair he]
  · congr 1
    · apply sum_eq_single_of_mem j (mem_univ _)
      intro k _ hk
      by_contra hn
      rcases hf i k hn with h|h
      · exact hk h.2
      exact he h.1
    apply sum_eq_single_of_mem i (mem_univ _)
    intro k _ hk
    by_contra hn
    rcases hf j k hn with h|h
    · exact he h.1.symm
    exact hk h.2
  intro k _ hk
  rw [mem_insert,mem_singleton,not_or] at hk
  apply sum_eq_zero
  intro l _
  by_contra hn
  rcases hf k l hn with h|h
  · exact hk.1 h.1
  exact hk.2 h.1

omit [Fintype I] in
theorem patch_map {X Y} (g : X → Y) (c : I → X) (a b : I) (u v : X) :
    patch (fun i => g (c i)) a b (g u) (g v) = fun i => g (patch c a b u v i) := by
  funext t
  simp only [patch,update_apply]
  split_ifs <;> rfl

theorem Reduced.two_terms (hr : Reduced R) (hc : Oct c) (hab : a ≠ b) (x : Space) :
    R (patch (fun i => basisVec (c i)) a b x x) =
    x (c a) * x (c b) * (entry R c + entry R (c ∘ Equiv.swap a b)) := by
  rw [patch,two_expand R _ hab]
  let f (i j : Ax) := x i * x j * entry R (patch c a b i j)
  have he (i j) (hn : f i j ≠ 0) :=
    hc.two_choices (hr.oct hc.order.le (right_ne_zero_of_mul hn)) hab
  have eq := Symmetry.two_terms f (hc.1.ne hab) he
  simp only [f,patch_orig,patch_swap c hab] at eq
  rw [mul_comm (x (c b)) (x (c a))] at eq
  rw [mul_add,← eq]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (fun v => x i * x j * R v) (patch_map basisVec c a b i j)

end
end Leech24.Symmetry
