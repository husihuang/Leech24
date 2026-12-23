import Leech24.Equation23
import Leech24.SelectedSum
import Leech24.FlexibleReduction

/-!
# A common lattice with the selected weights on parity classes
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Extraction Coordinates
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {B : BCode} {d ℓ : ℕ}

def MarkedCommon (e : Flexible.Bundle L s) (B : BCode) :=
  ∀ u ∈ e.π₀.lifts.gamma, Dual e.N (u+u) → Dual (precode (labels L) B) (pull e.P u)

theorem marked_common (he : e.Small d ℓ) :
    ∃ B : BCode, Nat.card B = 2^(24-(d+ℓ)) ∧ MarkedCommon e B := by
  let H := e.π₀.lifts.gammaLattice grid_even
  have hH : grid ≤ H := e.π₀.lifts.base_subset grid_even
  have hN : H ≤ e.N := e.π₀.lifts.gamma_le grid_even e.π₀.sub e.π₀.lifts_mem
  obtain ⟨ht,hi⟩ := lattice_between H hH hN
  letI := ht
  letI := hi
  have h₂ : ∀ u ∈ H, u+u ∈ grid := fun _ hu => e.π₀.lifts.gamma_double hu
  have hd : Nat.card (twoPart e.group) = 2^d := Nat.card_eq_fintype_card.trans he.card
  have hℓ : grid.toAddSubgroup.relIndex H.toAddSubgroup = 2^ℓ :=
    (TwoLifts.gamma_index grid_even e.π₀.faithful).trans he.radical
  obtain ⟨B,hB,h⟩ := admissible_labels e.π₀ (transport e.represents (labels L))
    grid_even hH h₂ hd hℓ (by linarith [he.small])
  exact ⟨B,hB,fun u hu hd => kernel_pair e.represents (labels L) h hu hd⟩

structure MarkedChoice (e : Flexible.Bundle L s) (d ℓ : ℕ) (B : BCode) : Prop where
  small : e.Small d ℓ
  card : Nat.card B = 2^(24-(d+ℓ))
  common : MarkedCommon e B

theorem choose_marked (he : e.Small d ℓ) : ∃ B, MarkedChoice e d ℓ B := by
  obtain ⟨B,hB,h⟩ := marked_common he
  exact ⟨B,he,hB,h⟩

namespace MarkedChoice

theorem index (a : MarkedChoice e d ℓ B) :
    (E L B).toAddSubgroup.relIndex L.toAddSubgroup = 2^(d+ℓ) :=
  precode_index _ _ (by linarith [a.small.small]) a.card

theorem volume (a : MarkedChoice e d ℓ B) :
    ZLattice.covolume (E L B) = 2^(d+ℓ)*ZLattice.covolume L :=
  precode_vol _ _ (by linarith [a.small.small]) a.card


theorem equation23 (a : MarkedChoice e d ℓ B) :
    HasSum (fun v : E L B => Selection.mark L v.val) (2*((2:ℝ)^(24-(d+ℓ))-1)) :=
  Selection.equation1 (Choice.contains L B) (Choice.sub L B)
    (by linarith [a.small.small]) a.index

theorem dual_min (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] (B : BCode)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) {u : Space}
    (hu : Dual (E L B) u) (hn : u ≠ 0) : 64/100 < q u := by
  have he : u+u ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero hn
  have ht := Relaxed.dual_minimum (by simp [Space,Ax]) hm hc
    (precode_dual (labels L) B hu) he
  rw [q_double] at ht; linarith

end MarkedChoice

end
end Leech24.Intermediate
