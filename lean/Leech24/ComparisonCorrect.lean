import Leech24.MissingSeventh
import Leech24.ComparisonLifts
import Leech24.ChangeFormulas

/-!
# Meaning of each of the three numerical outcomes in Table B4
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def Correct (p : ℕ) (B : ZVec) (h : ℤ) (keep : Choice → Prop) (out : ℕ) :=
  (∀ s : ℕ, (selected p B h keep ∩ lifts p B h s).ncard ≤ (lifts p B h s).ncard) ∧
  (out = 1 ↔ below p B h) ∧
  (out = 2 ↔ ¬below p B h ∧ selected p B h keep ⊂ through p B h (cutoff p)) ∧
  (out = 0 ↔ ¬below p B h ∧ selected p B h keep = through p B h (cutoff p))

theorem correct_of_cases {A D : Prop} [Decidable A] [Decidable D]
    {keep : Choice → Prop} (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (ha : below p B h ↔ A) (hd : ¬A → (missing p B (phase B h) keep ↔ D)) :
    Correct p B h keep (if A then 1 else if D then 2 else 0) := by
  refine ⟨no_overestimate hp hr he keep h,?_,?_,?_⟩
  · by_cases hh : A
    · simp [ha,hh]
    simp [ha,hh]
    split <;> decide
  · rw [ha,← missing_iff hp hr he keep]
    by_cases hh : A
    · simp [hh]
    simp [hh,hd hh]
  rw [ha]
  by_cases hh : A
  · simp [hh]
  have hs : selected p B h keep ⊆ through p B h (cutoff p) := selected_subset hp hr he keep
  have hn : selected p B h keep = through p B h (cutoff p) ↔ ¬D := by
    rw [← hd hh,missing_iff hp hr he keep]
    exact ⟨fun h₀ h₁ => h₁.2 h₀.ge,fun h₀ =>
      Set.Subset.antisymm hs (Classical.byContradiction fun h₁ => h₀ ⟨hs,h₁⟩)⟩
  simp [hh,hn]

theorem correct3 (hr : Reduced 3 B) (he : 2 ∣ tot B) (h : ℤ) :
    Correct 3 B h (keep3 B)
      (at3 (many B 0) (many B 1) (many B 2) (many B 3) (phase B h)) := by
  rw [at3,← energy3 hr,← cheap3_eq hr,label3]
  apply correct_of_cases (Or.inl rfl) hr he
  · rw [below_iff (Or.inl rfl) hr he (close_bound 3 B)]
    change 7*(Frame.energy B + 12*phase B h*best (close 3 B) 3 1) < 288 ↔ _
    omega
  exact fun hc => missing3 hr (phase_bound B h) (Nat.le_of_not_lt hc)

theorem correct7 (hr : Seven B) (he : 2 ∣ tot B) (h : ℤ) :
    Correct 7 B h (keep7 B)
      (at7 (many B 1) (many B 2) (many B 3) (many B 4) (many B 5) (many B 6)
        (phase B h)) := by
  rw [at7,← energy7 hr,← cheap7_eq hr,← cheap7_eq hr,← cheap7_eq hr,← dear7_eq hr,label7]
  apply correct_of_cases (Or.inr rfl) hr.reduced he
  · rw [below_iff (Or.inr rfl) hr.reduced he hr.upper]
    change 7*(Frame.energy B + 28*phase B h*best (close 7 B) 6 1) < 1568 ↔ _
    omega
  exact fun hc => missing7 hr (phase_bound B h) (Nat.le_of_not_lt hc)

end
end Leech24.Comparison
