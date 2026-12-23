import Leech24.Price7_00
import Leech24.Price7_01
import Leech24.Price7_02
import Leech24.Price7_03
import Leech24.Price7_04
import Leech24.Price7_05
import Leech24.Price7_06
import Leech24.Price7_07
import Leech24.Price7_08
import Leech24.Price7_09
import Leech24.Price7_10
import Leech24.Price7_11
import Leech24.Price7_12
import Leech24.Price7_13
import Leech24.Price7_14
import Leech24.Price7_15
import Leech24.Price7_16
import Leech24.Price7_17
import Leech24.Price7_18
import Leech24.Price7_19
import Leech24.Price7_20
import Leech24.Price7_21
import Leech24.Price7_22
import Leech24.Price7_23
import Leech24.Price7_24

/-!
# All 325 ordered block lengths at order seven

All multipliers and hints are untrusted. Each instance is checked
by the Lean kernel against the predicate in PriceRows.
-/
namespace Leech24.Frame
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 16384

theorem seven_all {n : Trip} (h : size3 n = 24) : Excluded ⟨7,n,0⟩ 1024 := by
  rcases n with ⟨a,b,c⟩
  change a+b+c = 24 at h
  rw [show c = 24-a-b by omega]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 20 ∨ a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prices7_0 (by omega)
  · exact prices7_1 (by omega)
  · exact prices7_2 (by omega)
  · exact prices7_3 (by omega)
  · exact prices7_4 (by omega)
  · exact prices7_5 (by omega)
  · exact prices7_6 (by omega)
  · exact prices7_7 (by omega)
  · exact prices7_8 (by omega)
  · exact prices7_9 (by omega)
  · exact prices7_10 (by omega)
  · exact prices7_11 (by omega)
  · exact prices7_12 (by omega)
  · exact prices7_13 (by omega)
  · exact prices7_14 (by omega)
  · exact prices7_15 (by omega)
  · exact prices7_16 (by omega)
  · exact prices7_17 (by omega)
  · exact prices7_18 (by omega)
  · exact prices7_19 (by omega)
  · exact prices7_20 (by omega)
  · exact prices7_21 (by omega)
  · exact prices7_22 (by omega)
  · exact prices7_23 (by omega)
  · exact prices7_24 (by omega)

end
end Leech24.Frame
