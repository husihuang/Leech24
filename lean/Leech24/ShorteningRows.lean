import Leech24.ShorteningData

/-!
# The 35 integer verifications, independent of the assumed code cardinality
-/
namespace Leech24.Shortened
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

theorem test11_0 : Entry 11 0 := by decide +kernel
theorem test12_0 : Entry 12 0 := by decide +kernel
theorem test13_0 : Entry 13 0 := by decide +kernel
theorem test14_0 : Entry 14 0 := by decide +kernel
theorem test15_0 : Entry 15 0 := by decide +kernel
theorem test16_0 : Entry 16 0 := by decide +kernel
theorem test17_0 : Entry 17 0 := by decide +kernel
theorem test18_15 : Entry 18 15 := by decide +kernel
theorem test18_16 : Entry 18 16 := by decide +kernel
theorem test18_17 : Entry 18 17 := by decide +kernel
theorem test18_18 : Entry 18 18 := by decide +kernel
theorem test19_16 : Entry 19 16 := by decide +kernel
theorem test19_17 : Entry 19 17 := by decide +kernel
theorem test19_18 : Entry 19 18 := by decide +kernel
theorem test19_19 : Entry 19 19 := by decide +kernel
theorem test20_17 : Entry 20 17 := by decide +kernel
theorem test20_18 : Entry 20 18 := by decide +kernel
theorem test20_19 : Entry 20 19 := by decide +kernel
theorem test20_20 : Entry 20 20 := by decide +kernel
theorem test21_18 : Entry 21 18 := by decide +kernel
theorem test21_19 : Entry 21 19 := by decide +kernel
theorem test21_20 : Entry 21 20 := by decide +kernel
theorem test21_21 : Entry 21 21 := by decide +kernel
theorem test22_19 : Entry 22 19 := by decide +kernel
theorem test22_20 : Entry 22 20 := by decide +kernel
theorem test22_21 : Entry 22 21 := by decide +kernel
theorem test22_22 : Entry 22 22 := by decide +kernel
theorem test23_20 : Entry 23 20 := by decide +kernel
theorem test23_21 : Entry 23 21 := by decide +kernel
theorem test23_22 : Entry 23 22 := by decide +kernel
theorem test23_23 : Entry 23 23 := by decide +kernel
theorem test24_21 : Entry 24 21 := by decide +kernel
theorem test24_22 : Entry 24 22 := by decide +kernel
theorem test24_23 : Entry 24 23 := by decide +kernel
theorem test24_24 : Entry 24 24 := by decide +kernel

theorem checked {m t : ℕ} (h : Listed m t) : Entry m t := by
  rcases h with ⟨h₁,h₂,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · rcases (show m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact test11_0
    · exact test12_0
    · exact test13_0
    · exact test14_0
    · exact test15_0
    · exact test16_0
    · exact test17_0
  rcases (show m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (show t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl|rfl|rfl|rfl
    · exact test18_15
    · exact test18_16
    · exact test18_17
    · exact test18_18
  · rcases (show t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 by omega) with rfl|rfl|rfl|rfl
    · exact test19_16
    · exact test19_17
    · exact test19_18
    · exact test19_19
  · rcases (show t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 by omega) with rfl|rfl|rfl|rfl
    · exact test20_17
    · exact test20_18
    · exact test20_19
    · exact test20_20
  · rcases (show t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 by omega) with rfl|rfl|rfl|rfl
    · exact test21_18
    · exact test21_19
    · exact test21_20
    · exact test21_21
  · rcases (show t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 by omega) with rfl|rfl|rfl|rfl
    · exact test22_19
    · exact test22_20
    · exact test22_21
    · exact test22_22
  · rcases (show t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 by omega) with rfl|rfl|rfl|rfl
    · exact test23_20
    · exact test23_21
    · exact test23_22
    · exact test23_23
  · rcases (show t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 by omega) with rfl|rfl|rfl|rfl
    · exact test24_21
    · exact test24_22
    · exact test24_23
    · exact test24_24

end
end Leech24.Shortened
