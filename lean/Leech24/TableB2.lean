import Leech24.ExteriorSyndrome
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Dimension and exterior bounds of Table B2
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


def maxDimension (k : ℕ) : ℕ :=
  if k < 16 then 1 else if k < 20 then 5 else if k = 20 then 7 else 9

theorem block_size (C : BCode) :
    Nat.card C = 2 ^ finrank (ZMod 2) C := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_eq_fintype_card (α := ZMod 2),ZMod.card]

theorem table_B2 {N : Submodule ℤ Space} {w : Word} {f : Finset Ax}
    (hw : BlockWord N w) (hf : Shortest N w f) :
    finrank (ZMod 2) (block N w) ≤ maxDimension (supp w).card ∧
    f.card ≤ maxExterior (supp w).card := by
  refine ⟨?_,hf.bound hw⟩
  have hl : maxShort (supp w).card < 2^(maxDimension (supp w).card + 1) := by
    rcases hw.sizes with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  have hi := hw.size_upper.trans_lt hl
  rw [shortSize,block_size] at hi
  by_contra! he
  exact hi.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) he)

end
end Leech24.Frame
