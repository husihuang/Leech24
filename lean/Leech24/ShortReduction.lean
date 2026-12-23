import Leech24.Griesmer
import Leech24.ActualRates

/-!
# Converting a large support into an unconditional shortened distribution
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {C : BCode} {A : Finset Ax}

theorem short_sub (C : BCode) (A : Finset Ax) : Short C A ≤ C :=
  fun _ hx => hx.1

theorem short_effective (C : BCode) (A : Finset Ax) : effective (Short C A) ⊆ A :=
  effective_subset.mpr fun c => c.property.2

theorem shortening_bound (hb : 1024 ≤ Nat.card C) (ha : 14 ≤ A.card) :
    2^(A.card-14) ≤ Nat.card (Short C A) := by
  have hx : A.card ≤ 24 := by simpa [Ax] using Finset.card_le_univ A
  have hs := short_syndrome (C := C) (s := A) (r := Aᶜ) (fun c _ => outside_iff c A)
  have ht : (Aᶜ:Finset Ax).card = 24 - A.card := by simp [Ax,Finset.card_compl]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(Aᶜ:Finset Ax).card by positivity)
  rw [← hs,← pow_add,ht,show 24 - A.card + (A.card-14) = 10 by omega]
  exact hb.trans (Nat.le_mul_of_pos_left _ Nat.card_pos)

theorem short_lengths (hd : DistanceEight N) (hb : 1024 ≤ Nat.card (code N))
    (ha : 18 ≤ A.card) :
    A.card-3 ≤ (effective (Short (code N) A)).card ∧
      (effective (Short (code N) A)).card ≤ A.card := by
  have hx := griesmer_eight hd (short_sub _ A)
    (show 3 ≤ A.card-14 by omega) (shortening_bound hb (by omega))
  exact ⟨by omega,Finset.card_le_card (short_effective _ A)⟩

end
end Leech24.Frame
