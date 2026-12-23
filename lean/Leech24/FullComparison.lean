import Leech24.AllSeeds
import Leech24.Comparison0
import Leech24.Comparison1
import Leech24.Comparison2
import Leech24.Comparison3
import Leech24.Comparison4
import Leech24.Comparison5
import Leech24.Comparison6
import Leech24.Comparison7
import Leech24.Comparison8
import Leech24.Comparison9
import Leech24.Comparison10
import Leech24.Comparison11
import Leech24.Comparison12
import Leech24.Comparison13
import Leech24.Comparison14

/-!
# All rows of Table 6 and the reduction to a small deformation
-/
namespace Leech24.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}

theorem Situation.rows (a : Situation e n ℓ C) :
    ∀ b ∈ Table.rows, Solved L (n+ℓ) s b := by
  simp only [Table.rows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨part0 a,
    part1 a,
    part2 a,
    part3 a,
    part4 a,
    part5 a,
    part6 a,
    part7 a,
    part8 a,
    part9 a,
    part10 a,
    part11 a,
    part12 a,
    part13 a,
    part14 a⟩

theorem comparison (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) : Comparison L := by
  intro s e n ℓ hs
  obtain ⟨C,hC⟩ := Intermediate.choose hs
  have hD := source hC hm hc (density_data hm hc ha).lower
  have h : Situation e n ℓ C := ⟨hm,hc,ha,seedBook_valid,hC,hD⟩
  exact combine h.rows

theorem recognition (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) : SmallImage L :=
  recognition_of_comparison hm hc (density_data hm hc ha) (comparison hm hc ha)

end
end Leech24.Rows
