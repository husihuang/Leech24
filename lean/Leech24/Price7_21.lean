import Leech24.PriceSplit

/-!
# Order seven, first block length 21

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

private theorem e7_21_0 : Excluded ⟨7,(21,0,3),0⟩ 1024 :=
  .byZero 1 192 (by decide +kernel)

private theorem e7_21_1 : Excluded ⟨7,(21,1,2),0⟩ 1024 :=
  .byZero 1 200 (by decide +kernel)

private theorem e7_21_2 : Excluded ⟨7,(21,2,1),0⟩ 1024 :=
  .byZero 1 152 (by decide +kernel)

private theorem e7_21_3 : Excluded ⟨7,(21,3,0),0⟩ 1024 :=
  .byZero 1 216 (by decide +kernel)

theorem prices7_21 {b : ℕ} (h : b ≤ 3) :
    Excluded ⟨7,(21,b,24-21-b),0⟩ 1024 := by
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with
    rfl|rfl|rfl|rfl
  · exact e7_21_0
  · exact e7_21_1
  · exact e7_21_2
  · exact e7_21_3

end
end Leech24.Frame
