import Leech24.MarkedLattice
import Leech24.Equation27

/-!
# The short-vector sum on the selected common lattice
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Extraction Coordinates
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {B : BCode} {d ℓ : ℕ}


open Short

theorem MarkedChoice.equation27 (c : MarkedChoice e d ℓ B) (hm : MinSq (L : Set Space) 4) :
    (Nat.card {x // (model L B hm).S x} : ℝ) ≤ Model.alpha (d+ℓ) * 2^(24-(d+ℓ)) ∧
    (Nat.card {v : E L B // 0 < q v.val ∧ q v.val < 16/3} : ℝ) ≤ Model.cap (d+ℓ) ∧
    HasSum (fun v : E L B => shortWeight (q v.val))
      (Nat.card {v : E L B // 0 < q v.val ∧ q v.val < 16/3} : ℝ) := by
  letI : Fintype B := Fintype.ofFinite _
  let m := model L B hm
  have hp : (fun v : E L B => 0 < q v.val ∧ q v.val < 16/3) = m.ok := by
    funext v
    apply propext
    change _ ↔ v ≠ 0 ∧ _
    refine and_congr ?_ Iff.rfl
    exact ⟨fun he hz => by subst v; simp at he,fun he => q_pos (fun hh => he (Subtype.ext hh))⟩
  have hh : (fun v : E L B => shortWeight (q v.val)) =
      {r | m.ok r}.indicator (fun _ => (1:ℝ)) := by
    ext v
    simp only [Set.indicator,Set.mem_setOf_eq,← hp,shortWeight]
  rw [hp,m.size_eq,Nat.cast_mul,Nat.cast_ofNat,hh]
  refine ⟨?_,m.estimate c.small.small c.small.even c.card,m.sum_indicator⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact m.fraction c.small.small c.small.even c.card

end
end Leech24.Intermediate
