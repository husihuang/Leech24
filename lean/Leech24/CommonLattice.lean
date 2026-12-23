import Leech24.IntermediateSize
import Leech24.TransportLabels
import Leech24.Annihilator

/-!
# One intermediate lattice for every frequency and every eigenbasis
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}
variable {P : Space ≃L[ℝ] Space}
variable {s : ℝ} {d ℓ : ℕ}

theorem kernel_pair (h : Represents N P L) (c : Projection (twice L) L Word)
    {B : BCode} (hB : ∀ z ∈ B, ∃ v : N, Dual H v.val ∧ (transport h c).π v = z)
    (hu : u ∈ H) (hd : Dual N (u+u)) : Dual (precode c B) (pull P u) := by
  intro x hx
  obtain ⟨hx,hb⟩ := (precode_iff c B).mp hx
  obtain ⟨v,hv,he⟩ := hB _ hb
  have ha := c.same.mp (show c.π ⟨T P v.val,(h _).mp v.property⟩ = c.π ⟨x,hx⟩ from he)
  obtain ⟨y,hy,hh⟩ := mem_twice.mp ha
  obtain ⟨z,hz,hz'⟩ := h.onto y hy
  have hi : x = T P v.val - T P (z+z) := by
    rw [map_add,show T P z = y from hz']
    change T P v.val-x = y+y at hh
    rw [← hh]; abel
  rw [hi,inner_sub_right,pull_pair,pull_pair,real_inner_comm v.val u,inner_add_right,
    ← inner_add_left]
  exact (hv _ hu).sub (hd _ hz)

variable [DiscreteTopology L] [IsZLattice ℝ L] {e : Decomposition L s}

def Common (e : Decomposition L s) (B : BCode) :=
  ∀ u ∈ e.π₀.lifts.gamma, Dual e.N (u+u) → Dual (precode (labels L) B) (pull e.P u)

theorem common_exists (he : e.Small d ℓ) :
    ∃ B : BCode, Nat.card B = 2^(24-(d+ℓ)) ∧ Common e B := by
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

end
end Leech24.Intermediate
