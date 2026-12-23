import Leech24.BlockAverage

/-!
# Exclusion of two or more exterior half-integers
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {a w : Word}

theorem exclude_multiple (hw : BlockWord N w) (hF : LargeImage N F)
    (hb : budget F < 0.745) (ha : ModIn N (basePoint w a))
    (hh : Shortest N w (exterior w a)) :
    (exterior w a).card ≤ 1 := by
  by_contra! hn
  have hm : 2 ≤ (exterior w a).card := hn
  have he := multiple_necessary hw hF hb ha hm
  have hs := hh.bound hw
  have ht := rest_total hh.disj
  have hl : (supp w).card ≤ 10 → 11 ≤ (rest w (exterior w a)).card := hh.small_rest hw
  have hu : ¬ (((supp w).card = 8 ∧ (exterior w a).card = 5) ∨
      ((supp w).card = 12 ∧ (exterior w a).card = 3)) := no_residual hw hF hb ha hh
  have hv : ((supp w).card = 8 ∧ (2 ≤ (exterior w a).card ∧ (exterior w a).card ≤ 4)) ∨
      ((supp w).card = 10 ∧ 2 ≤ (exterior w a).card ∧ (exterior w a).card ≤ 3) ∨
      ((supp w).card = 12 ∧ (exterior w a).card = 2) ∨
      ((supp w).card = 16 ∧ 2 ≤ (exterior w a).card ∧ (exterior w a).card ≤ 3) := by
    have := hw.sizes
    unfold maxExterior at hs
    split_ifs at hs <;> omega
  rcases hv with ⟨hk,h₁,h₂⟩|⟨hk,h₁,h₂⟩|⟨hk,h₁⟩|⟨hk,h₁,h₂⟩
  · rcases (show (exterior w a).card = 2 ∨ (exterior w a).card = 3 ∨
        (exterior w a).card = 4 by omega) with h|h|h <;>
      rw [hk,h] at he <;> norm_num [maxCopies,exteriorCost] at he
  · rcases (show (exterior w a).card = 2 ∨ (exterior w a).card = 3 by omega) with h|h <;>
      rw [hk,h] at he <;> norm_num [maxCopies,exteriorCost] at he
  · rw [hk,h₁] at he; norm_num [maxCopies,exteriorCost] at he
  · rcases (show (exterior w a).card = 2 ∨ (exterior w a).card = 3 by omega) with h|h <;>
      rw [hk,h] at he <;> norm_num [maxCopies,exteriorCost] at he

end
end Leech24.Frame
