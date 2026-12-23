import Leech24.PriceSplit

/-!
# Order seven, first block length 20

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

private theorem e7_20_0 : Excluded ⟨7,(20,0,4),0⟩ 1024 :=
  .byZero 1 280 (by decide +kernel)

private theorem e7_20_1 : Excluded ⟨7,(20,1,3),0⟩ 1024 :=
  .byZero 1 232 (by decide +kernel)

private theorem e7_20_2 : Excluded ⟨7,(20,2,2),0⟩ 1024 :=
  .byZero 1 184 (by decide +kernel)

private theorem e7_20_3 : Excluded ⟨7,(20,3,1),0⟩ 1024 :=
  .byZero 1 192 (by decide +kernel)

private theorem e7_20_4 : Excluded ⟨7,(20,4,0),0⟩ 1024 :=
  .byZero 1 144 (by decide +kernel)

theorem prices7_20 {b : ℕ} (h : b ≤ 4) :
    Excluded ⟨7,(20,b,24-20-b),0⟩ 1024 := by
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · exact e7_20_0
  · exact e7_20_1
  · exact e7_20_2
  · exact e7_20_3
  · exact e7_20_4

end
end Leech24.Frame
