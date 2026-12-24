import Leech24.ExactProfile
import Leech24.ProfileDecisions
import Leech24.FractionOptimum

/-!
# The integer columns of Table B6 are exact on the whole truncation
-/
namespace Leech24.Shortened.Example
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Comparison Ternary

/-- Even weights in the shortened code are at most fourteen. The
baseline squared norm is at least 30, so every third choice exceeds 64. -/
theorem full_columns (D : Parts) (hD : D.sizes = (6,18,0)) (c : Word)
    {w : ℕ} (hw : D.weights c = (0,w,0)) (hw' : w ≤ 14) (he : 2 ∣ w)
    (h : ℕ) (s : Fin 65) :
    entry w h s = ((lifts 3 (baseVec 3 1 (D.labels 3) c) h s).ncard:ℤ) := by
  let B := baseVec 3 1 (D.labels 3) c
  let x : Four := ⟨6,w,18-w,0⟩
  have hR : Realized 3 1 (input3 x) B := by
    have hh := realize D c 3 1
    rw [hD,hw] at hh
    exact hh
  have he' : 2 ∣ tot B := even3 hR (by simpa [x,Four.odd] using he)
  have hB := bounded3 hR
  have hq : 30 ≤ Frame.energy B := by
    have hi := hist3_eq hR
    have h₁ : many B 1 = w := congrArg Four.b hi
    have h₂ : many B 2 = 18-w := congrArg Four.c hi
    have h₃ : many B 3 = 0 := congrArg Four.d hi
    rw [energy3 hB,h₁,h₂,h₃]
    omega
  change (grouped 3 1 (6,18,0) (0,w,0)).count 3 h s = _
  rw [← hD,← hw,D.grouped_eq]
  have hc : s.val ≤ 64 := Nat.le_of_lt_succ s.isLt
  exact profile_exact (Or.inl rfl) hB he' hc (by omega) h

def survivor (w h : ℕ) := (w = 8 ∨ w = 10) ∧ h ≤ 1

theorem survivors {w h : ℕ} (hw : 8 ≤ w) (ht : w ≤ 15) (he : 2 ∣ w) (hh : h ≤ 1) :
    (∀ s : Fin 65, entry w h s ≤ (layerLimit 3 s:ℤ)) ↔ survivor w h := by
  have hx : w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14 := by omega
  have hy : h = 0 ∨ h = 1 := by omega
  refine ⟨fun hp => ⟨?_,hh⟩,?_⟩
  · rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hy with rfl|rfl
      · exact False.elim (discard.1.not_ge (hp ⟨36,by decide⟩))
      exact False.elim (discard.2.1.not_ge (hp ⟨48,by decide⟩))
    rcases hy with rfl|rfl
    · exact False.elim (discard.2.2.1.not_ge (hp ⟨42,by decide⟩))
    exact False.elim (discard.2.2.2.not_ge (hp ⟨30,by decide⟩))
  rintro ⟨h₀,_⟩ s
  obtain ⟨_,a,b,c,d⟩ := columns s
  obtain ⟨e,f,g,i⟩ := capacities
  rcases h₀ with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [a];split
    next h => rw [h,e];decide
    exact Int.natCast_nonneg _
  · rw [b];split
    next h => rw [h,f];decide
    exact Int.natCast_nonneg _
  · rw [c];split
    next h => rw [h,g];decide
    exact Int.natCast_nonneg _
  rw [d];split
  next h => rw [h,i];decide
  exact Int.natCast_nonneg _

end
end Leech24.Shortened.Example
