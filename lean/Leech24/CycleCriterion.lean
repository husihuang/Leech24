import Leech24.CheckedForm
import Leech24.CycleMove

/-!
# Simultaneous strict displacements on all components, inequality (C5)
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

open Rigidity
variable {T : Space ≃L[ℝ] Space} {S : Strain T} {A : Hole Standard.Λ (Fin r) (Fin n)}

variable {F : Form} {X : Atlas n}

def totalCharge (F : Form) (S : Strain T) (A : Hole Standard.Λ (Fin r) (Fin n)) :=
  ∑ a, F.score (loss S A a)

theorem Checked.no_cover [NeZero r] (h : Checked X F) (hg : IsGram A.y)
    (hl : totalCharge F S A < F.level)
    (hu : totalCharge F S A < 2/n*(S.J - ((n:ℝ)+1)*2.3)) :
    ¬ DeformedCover T := by
  have ha (a : Fin r) : F.score (loss S A a) ≤ F.level := by
    apply le_trans _ hl.le
    exact single_le_sum (f := fun j => F.score (loss S A j))
      (fun j _ => (h.positive (loss_lower S A j)).le) (mem_univ a)
  have hs (a) := h.usable (loss_lower S A a) (ha a)
  unfold StrictSolution at hs
  choose w hw he hsum using hs
  apply cycle_shift hg S hw _ he
  refine lt_trans ?_ hu
  rw [Hole.cost,totalCharge,Fintype.card_fin]
  refine sum_lt_sum_of_nonempty univ_nonempty (fun a _ => ?_)
  rw [div_lt_iff₀ (len_pos n),mul_comm]
  exact hsum a

theorem Checked.barrier [NeZero r] (h : Checked X F) (hg : IsGram A.y)
    (hc : DeformedCover T) (S : Strain T) :
    min F.level (2/n*(S.J - ((n:ℝ)+1)*2.3)) ≤ totalCharge F S A := by
  by_contra! he
  exact h.no_cover hg (lt_min_iff.mp he).1 (lt_min_iff.mp he).2 hc

end
end Leech24.Cycles
