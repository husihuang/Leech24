import Leech24.PriceSplit

/-!
# Order seven, first block length 19

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

private theorem e7_19_0 : Excluded ⟨7,(19,0,5),0⟩ 1024 :=
  .verify
    [(9426511,.cap 3 260), (3285728,.cap 3 288), (1795855,.cap 3 302), (2289195,.cap 1 228), (3801476,.cap 1 242), (7648656,.cap 1 256), (3824328,.cap 1 284), (633579,.cap 1 298), (8979277,.cap 2 226), (1727636,.cap 2 254), (3285728,.cap 2 296), (358950,.split (2,0,0)), (34167,.split (0,0,2)), (19547,.split (3,0,0)), (7767,.split (2,0,1)), (57557,.split (1,0,2)), (110568,.split (0,0,3)), (55551,.split (4,0,0)), (5905,.split (3,0,1)), (13661,.split (2,0,2)), (3545,.whole 5)] 999927
    0xc81ac000000d4593800000cb9350000000000034366a0000033c694000003514c6d45a1800000d29ac000000d7da8800000000003586cc0000036d6be0000026a6e8d99ba000000dedb6800000001c1000000000003890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000638000000000000000000000000000000000000000000000000000000000000000574bc8000000000000000000000000000000001802c80000000000000000000000590a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (up_more (by decide +kernel)
    (by decide +kernel))))))))))))))))))))

private theorem e7_19_1 : Excluded ⟨7,(19,1,4),0⟩ 1024 :=
  .byZero 1 264 (by decide +kernel)

private theorem e7_19_2 : Excluded ⟨7,(19,2,3),0⟩ 1024 :=
  .byZero 1 216 (by decide +kernel)

private theorem e7_19_3 : Excluded ⟨7,(19,3,2),0⟩ 1024 :=
  .byZero 1 224 (by decide +kernel)

private theorem e7_19_4 : Excluded ⟨7,(19,4,1),0⟩ 1024 :=
  .byZero 1 176 (by decide +kernel)

private theorem e7_19_5 : Excluded ⟨7,(19,5,0),0⟩ 1024 :=
  .byZero 1 240 (by decide +kernel)

theorem prices7_19 {b : ℕ} (h : b ≤ 5) :
    Excluded ⟨7,(19,b,24-19-b),0⟩ 1024 := by
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact e7_19_0
  · exact e7_19_1
  · exact e7_19_2
  · exact e7_19_3
  · exact e7_19_4
  · exact e7_19_5

end
end Leech24.Frame
