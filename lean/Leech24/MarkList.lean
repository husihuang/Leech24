import Leech24.EquationD5
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A nondecreasing list for each multiset of marks
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n k : ℕ}

def hist (p : Fin k → Fin n) (i : Fin n) : ℕ := ∑ t, if p t = i then 1 else 0

theorem hist_sum {A : Type*} [Semiring A] (p : Fin k → Fin n) (g : Fin n → A) :
    ∑ i, (hist p i:A) * g i = ∑ t, g (p t) := by
  simp only [hist,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem hist_card (p : Fin k → Fin n) : ∑ i, hist p i = k := by
  simpa using hist_sum p (fun _ => (1:ℕ))

theorem sorted_marks (f : Fin n → ℕ) (he : ∑ i, f i = k) :
    ∃ p : Fin k → Fin n, Monotone p ∧ hist p = f := by
  let e : Fin k ≃ (Σ i : Fin n, Fin (f i)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,he])
  let p := fun t => (e t).1
  refine ⟨p ∘ Tuple.sort p,Tuple.monotone_sort p,funext fun i => ?_⟩
  have hh : hist (p ∘ Tuple.sort p) i =
      ∑ j : (Σ l : Fin n, Fin (f l)), if j.1=i then (1:ℕ) else 0 :=
    Equiv.sum_comp ((Tuple.sort p).trans e) (fun j => if j.1=i then 1 else 0)
  rw [hh,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  simp

end
end Leech24.Intrusion
