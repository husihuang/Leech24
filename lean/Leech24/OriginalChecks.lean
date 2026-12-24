import Leech24.OriginalRows

/-!
# Column checks for Tables B1 and B3 and the whole-code bounds of B.8
-/
namespace Leech24.Shortened
noncomputable section
open Frame

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000

theorem first_zero :
    zeroFail (problem 9 0) 1 48 = true ∧ zeroFail (problem 10 0) 1 40 = true := by
  decide +kernel

theorem rowB1_11_0 : checkRow true 11 0 := by decide +kernel
theorem rowB1_12_0 : checkRow true 12 0 := by decide +kernel
theorem rowB1_13_0 : checkRow true 13 0 := by decide +kernel
theorem rowB1_14_0 : checkRow true 14 0 := by decide +kernel
theorem rowB1_15_0 : checkRow true 15 0 := by decide +kernel
theorem rowB1_16_0 : checkRow true 16 0 := by decide +kernel
theorem rowB1_17_0 : checkRow true 17 0 := by decide +kernel
theorem rowB8_11_0 : checkRow false 11 0 := by decide +kernel
theorem rowB8_12_0 : checkRow false 12 0 := by decide +kernel
theorem rowB8_13_0 : checkRow false 13 0 := by decide +kernel
theorem rowB8_14_0 : checkRow false 14 0 := by decide +kernel
theorem rowB8_15_0 : checkRow false 15 0 := by decide +kernel
theorem rowB8_16_0 : checkRow false 16 0 := by decide +kernel
theorem rowB8_17_0 : checkRow false 17 0 := by decide +kernel
theorem rowB8_18_15 : checkRow false 18 15 := by decide +kernel
theorem rowB8_18_16 : checkRow false 18 16 := by decide +kernel
theorem rowB8_18_17 : checkRow false 18 17 := by decide +kernel
theorem rowB8_18_18 : checkRow false 18 18 := by decide +kernel
theorem rowB8_19_16 : checkRow false 19 16 := by decide +kernel
theorem rowB8_19_17 : checkRow false 19 17 := by decide +kernel
theorem rowB8_19_18 : checkRow false 19 18 := by decide +kernel
theorem rowB8_19_19 : checkRow false 19 19 := by decide +kernel
theorem rowB8_20_17 : checkRow false 20 17 := by decide +kernel
theorem rowB8_20_18 : checkRow false 20 18 := by decide +kernel
theorem rowB8_20_19 : checkRow false 20 19 := by decide +kernel
theorem rowB8_20_20 : checkRow false 20 20 := by decide +kernel
theorem rowB8_21_18 : checkRow false 21 18 := by decide +kernel
theorem rowB8_21_19 : checkRow false 21 19 := by decide +kernel
theorem rowB8_21_20 : checkRow false 21 20 := by decide +kernel
theorem rowB8_21_21 : checkRow false 21 21 := by decide +kernel
theorem rowB8_22_19 : checkRow false 22 19 := by decide +kernel
theorem rowB8_22_20 : checkRow false 22 20 := by decide +kernel
theorem rowB8_22_21 : checkRow false 22 21 := by decide +kernel
theorem rowB8_22_22 : checkRow false 22 22 := by decide +kernel
theorem rowB8_23_20 : checkRow false 23 20 := by decide +kernel
theorem rowB8_23_21 : checkRow false 23 21 := by decide +kernel
theorem rowB8_23_22 : checkRow false 23 22 := by decide +kernel
theorem rowB8_23_23 : checkRow false 23 23 := by decide +kernel
theorem rowB8_24_21 : checkRow false 24 21 := by decide +kernel
theorem rowB8_24_22 : checkRow false 24 22 := by decide +kernel
theorem rowB8_24_23 : checkRow false 24 23 := by decide +kernel
theorem rowB8_24_24 : checkRow false 24 24 := by decide +kernel

theorem checked8 {m t : ℕ} (h : Listed m t) : checkRow false m t := by
  rcases h with ⟨h₁,h₂,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · rcases (show m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rowB8_11_0
    · exact rowB8_12_0
    · exact rowB8_13_0
    · exact rowB8_14_0
    · exact rowB8_15_0
    · exact rowB8_16_0
    · exact rowB8_17_0
  rcases (show m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (show t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_18_15
    · exact rowB8_18_16
    · exact rowB8_18_17
    · exact rowB8_18_18
  · rcases (show t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_19_16
    · exact rowB8_19_17
    · exact rowB8_19_18
    · exact rowB8_19_19
  · rcases (show t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_20_17
    · exact rowB8_20_18
    · exact rowB8_20_19
    · exact rowB8_20_20
  · rcases (show t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_21_18
    · exact rowB8_21_19
    · exact rowB8_21_20
    · exact rowB8_21_21
  · rcases (show t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_22_19
    · exact rowB8_22_20
    · exact rowB8_22_21
    · exact rowB8_22_22
  · rcases (show t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_23_20
    · exact rowB8_23_21
    · exact rowB8_23_22
    · exact rowB8_23_23
  · rcases (show t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 by omega) with rfl|rfl|rfl|rfl
    · exact rowB8_24_21
    · exact rowB8_24_22
    · exact rowB8_24_23
    · exact rowB8_24_24

theorem checked1 {m : ℕ} (h₁ : 11 ≤ m) (h₂ : m ≤ 17) : checkRow true m 0 := by
  rcases (show m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowB1_11_0
  · exact rowB1_12_0
  · exact rowB1_13_0
  · exact rowB1_14_0
  · exact rowB1_15_0
  · exact rowB1_16_0
  · exact rowB1_17_0

end
end Leech24.Shortened
