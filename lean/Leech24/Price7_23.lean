import Leech24.PriceSplit

/-!
# Order seven, first block length 23

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

private theorem e7_23_0 : Excluded ⟨7,(23,0,1),0⟩ 1024 :=
  .byZero 1 128 (by decide +kernel)

private theorem e7_23_1 : Excluded ⟨7,(23,1,0),0⟩ 1024 :=
  .byZero 1 192 (by decide +kernel)

theorem prices7_23 {b : ℕ} (h : b ≤ 1) :
    Excluded ⟨7,(23,b,24-23-b),0⟩ 1024 := by
  rcases (show b = 0 ∨ b = 1 by omega) with
    rfl|rfl
  · exact e7_23_0
  · exact e7_23_1

end
end Leech24.Frame
