import Leech24.ShorteningData
import Mathlib.Data.Fintype.Basic

/-!
# The five columns in the fractional example at effective length fifteen

All values use the signed polynomial and coefficient-extraction functions
of the order-three proof. Every allowed layer is covered, including those
whose total vanishes. All signed Krawtchouk inequalities are tested.
-/
namespace Leech24.Shortened.Example
noncomputable section
open Frame

def wt (w h : ℕ) : Kind := ((0,w,0),h)
def entry (w h s : ℕ) := amount (problem 18 15) (wt w h) 1 s
def χ (u v j w h : ℕ) := tagSign u v h w * kr 15 w j

set_option Elab.async false
set_option maxHeartbeats 5000000

theorem columns : ∀ s : Fin 65,
    entry 0 0 s = 0 ∧
    entry 8 0 s = (if s.val = 48 then 1 else 0) ∧
    entry 8 1 s = (if s.val = 60 then 10 else 0) ∧
    entry 10 0 s = (if s.val = 54 then 8 else 0) ∧
    entry 10 1 s = (if s.val = 42 then 1 else 0) := by decide +kernel

theorem discard :
    entry 12 0 36 > (layerLimit 3 36:ℤ) ∧
    entry 12 1 48 > (layerLimit 3 48:ℤ) ∧
    entry 14 0 42 > (layerLimit 3 42:ℤ) ∧
    entry 14 1 30 > (layerLimit 3 30:ℤ) := by decide +kernel

theorem capacities :
    layerLimit 3 48 = 3 ∧ layerLimit 3 60 = 717 ∧
    layerLimit 3 54 = 9 ∧ layerLimit 3 42 = 1 := by decide +kernel

theorem positivity_test : ∀ i j : Fin 2, ∀ r : Fin 16,
    0 ≤ 5*χ i j r 0 0 + 15*χ i j r 8 0 + 20*χ i j r 8 1 +
      4*χ i j r 10 0 + 4*χ i j r 10 1 := by decide +kernel

theorem capacity_test : ∀ s : Fin 65,
    5*entry 0 0 s + 15*entry 8 0 s + 20*entry 8 1 s +
    4*entry 10 0 s + 4*entry 10 1 s ≤ 5*(layerLimit 3 s:ℤ) := by decide +kernel

theorem used_chars : χ 1 0 0 0 0 = 1 ∧ χ 1 0 0 8 0 = 1 ∧ χ 1 0 0 8 1 = -1 ∧
    χ 1 0 0 10 0 = 1 ∧ χ 1 0 0 10 1 = -1 ∧
    χ 1 1 0 0 0 = 1 ∧ χ 1 1 0 8 0 = 1 ∧ χ 1 1 0 8 1 = -1 ∧
    χ 1 1 0 10 0 = -1 ∧ χ 1 1 0 10 1 = 1 := by decide +kernel

theorem used_column : entry 0 0 48 = 0 ∧ entry 8 0 48 = 1 ∧ entry 8 1 48 = 0 ∧
    entry 10 0 48 = 0 ∧ entry 10 1 48 = 0 := by decide +kernel

end
end Leech24.Shortened.Example
