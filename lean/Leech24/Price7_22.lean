import Leech24.PriceSplit

/-!
# Order seven, first block length 22

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

private theorem e7_22_0 : Excluded ⟨7,(22,0,2),0⟩ 1024 :=
  .byZero 1 160 (by decide +kernel)

private theorem e7_22_1 : Excluded ⟨7,(22,1,1),0⟩ 1024 :=
  .byZero 1 168 (by decide +kernel)

private theorem e7_22_2 : Excluded ⟨7,(22,2,0),0⟩ 1024 :=
  .byZero 1 120 (by decide +kernel)

theorem prices7_22 {b : ℕ} (h : b ≤ 2) :
    Excluded ⟨7,(22,b,24-22-b),0⟩ 1024 := by
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with
    rfl|rfl|rfl
  · exact e7_22_0
  · exact e7_22_1
  · exact e7_22_2

end
end Leech24.Frame
