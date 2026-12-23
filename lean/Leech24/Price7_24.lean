import Leech24.PriceSplit

/-!
# Order seven, first block length 24

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

private theorem e7_24_0 : Excluded ⟨7,(24,0,0),0⟩ 1024 :=
  .byZero 1 96 (by decide +kernel)

theorem prices7_24 {b : ℕ} (h : b ≤ 0) :
    Excluded ⟨7,(24,b,24-24-b),0⟩ 1024 := by
  rcases (show b = 0 by omega) with
    rfl
  · exact e7_24_0

end
end Leech24.Frame
