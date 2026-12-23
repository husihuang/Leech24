import Leech24.TraceIsometry
import Leech24.LatticeBound
import Leech24.Table

/-!
# The integrated reduction to density, small two-primary parameters and rigidity
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {L : Submodule ℤ Space} {s ρ : ℝ}

namespace Decomposition
variable (e : Decomposition L s)

abbrev group := Projection.Quot grid e.N
def π₀ : Projection grid e.N e.group := Projection.canonical e.exact_grid.sub

variable [DiscreteTopology L] [IsZLattice ℝ L]

instance groupFintype : Fintype e.group := by
  letI : Finite e.group := Projection.finite_quotient e.exact_grid.sub
  exact Fintype.ofFinite e.group

theorem card_eq : Fintype.card e.group = e.index :=
  (Nat.card_eq_fintype_card (α := e.group)).symm.trans e.π₀.index.symm

structure Small (d ℓ : ℕ) : Prop where
  gap : Switch.Gap L (8*s)
  card : Fintype.card (twoPart e.group) = 2^d
  radical : e.π₀.lifts.radical.card = 2^ℓ
  dvd : 2^d ∣ e.index
  le : ℓ ≤ d
  even : (d+ℓ)%2 = 0
  small : d+ℓ ≤ 18

end Decomposition

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem alternatives (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (h : DensityData L (rho L)) :
    SmallImage L ∨ ∃ s, ∃ e : Decomposition L s, ∃ d ℓ, e.Small d ℓ := by
  obtain ⟨s,_,_,hg,⟨e⟩⟩ := h.frame hm hc
  obtain ⟨d,ℓ,hd,hr,hdv,hl,he⟩ := e.π₀.card_data grid_even
  rw [e.card_eq] at hdv
  by_cases hj : 20 ≤ d+ℓ
  · exact Or.inl (e.recognize hm hc h hg e.π₀ hd hr hj)
  exact Or.inr ⟨s,e,d,ℓ,hg,hd,hr,hdv,hl,he,by omega⟩

def Comparison (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :=
  ∀ {s} (e : Decomposition L s) {d ℓ}, e.Small d ℓ →
    ∃ S : Table.Row → ℝ,
      (∀ b ∈ Table.rows, Table.Covers b (d+ℓ) (8000*s) → b.lower / (100000:ℝ) ≤ S b) ∧
      (∀ b ∈ Table.rows, Table.Covers b (d+ℓ) (8000*s) → S b ≤ b.upper / (100000:ℝ))

theorem recognition_of_comparison (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (h : DensityData L (rho L)) (hC : Comparison L) :
    SmallImage L := by
  rcases alternatives hm hc h with ha|⟨s,e,d,ℓ,hj⟩
  · exact ha
  obtain ⟨S,hl,hu⟩ := hC e hj
  have hh := Table.exclude (t := 8000*s) (loss := 0) hj.even
    (by linarith only [e.data.pos]) (by linarith only [e.data.small])
    (by norm_num) S (by simpa using hl) hu
  exact False.elim (not_le.mpr (show d+ℓ < 20 by linarith [hj.small]) hh)

end
end Leech24.Extraction
