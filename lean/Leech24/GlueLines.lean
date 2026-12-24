import Leech24.GlueStructure

/-!
# Coordinate lines, two groups of half-sums and their glue classes
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

abbrev GroupNo := Fin 3
abbrev LineNo := Fin 4

/-- Coordinates of twice each representative. The groups are axes,
even sign patterns and odd sign patterns, in that order. -/
def raw (g : GroupNo) (i : LineNo) : Y :=
  ![![vLabel, ![0,2,0,0], ![0,0,2,0], ![0,0,0,2]],
    ![s, ![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]],
    ![c, ![1,1,-1,1], ![1,-1,1,1], ![1,-1,-1,-1]]] g i

def point (g : GroupNo) (i : LineNo) : Record := (raw g i,0,0)

def negative (g : GroupNo) : Record :=
  (0, ![![1,0,0], ![0,0,1], ![0,1,0]] g,0)

def coefficient (e : Bool) (g : GroupNo) (i : LineNo) : ℤ :=
  if e then (if g = 1 then (if i = 0 then -2 else 2) else 1) else 2

def depth (e : Bool) : ℤ := if e then 1 else 2

def uniform (e : Bool) (g : GroupNo) := (e = false ∨ g ≠ 1)
instance (e : Bool) (g : GroupNo) : Decidable (uniform e g) := by
  unfold uniform;infer_instance

instance (e : Bool) (r : Record) : Decidable (Compatible e r) := by
  unfold Compatible;infer_instance

theorem point_check : ∀ (e : Bool) (g : GroupNo) (i : LineNo),
    Compatible e ((2:ℤ) • point g i) ∧ ¬Compatible e (point g i) ∧
    newQ e (point g i) = 400+4*coefficient e g i := by decide +kernel

theorem class_check : ∀ (e : Bool) (g h : GroupNo) (i j : LineNo),
    Compatible e (point g i-point h j) ↔ g = h := by decide +kernel

theorem negative_check : ∀ (e : Bool) (g : GroupNo), uniform e g →
    newQ e (negative g) = 400-4*depth e ∧
    ∀ i : LineNo, Compatible e (point g i-negative g) := by decide +kernel

def dot (g h : GroupNo) (i j : LineNo) : ℤ :=
  ∑ k, raw g i k * raw h j k

theorem dot_check : ∀ (g : GroupNo) (i j : LineNo),
    dot g g i j = if i = j then 4 else 0 := by decide +kernel

def sign (g h : GroupNo) (i j : LineNo) := dot h g i j / 2

theorem signs_check : ∀ (g h : GroupNo), g ≠ h →
    ∀ (i j : LineNo), sign g h i j = 1 ∨ sign g h i j = -1 := by decide +kernel

theorem switch_check : ∀ (g h : GroupNo), g ≠ h →
    ∀ (i k : LineNo), (∑ j, sign g h i j * raw g j k) = 2*raw h i k := by
  decide +kernel

theorem parity_check : ∀ (g h k : GroupNo), g ≠ h → g ≠ k → h ≠ k →
    ∀ (i l : LineNo), (∏ j, sign g h i j) = -(∏ j, sign g k l j) := by
  decide +kernel

end
end Leech24.SwitchTest
