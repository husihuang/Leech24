import Leech24.MarkedRows0
import Leech24.MarkedRows3
import Leech24.MarkedRows6
import Leech24.MarkedRows9
import Leech24.MarkedRows12
import Leech24.MarkedSeeds
import Leech24.RelaxedTable

/-!
# Identification at squared covering radius 2.000001
-/
namespace Leech24.Relaxed.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {C : BCode} {n ℓ : ℕ}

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


theorem gap_after_loss {b : Table.Row} (hb : b ∈ Table.rows) :
    (443:ℝ)/100000 ≤ (b.lower:ℝ)/100000 - 0.0012 - b.upper/100000 := by
  have ht : (b.upper:ℝ)+563 ≤ b.lower := by exact_mod_cast Table.all_gaps b hb
  linarith only [ht]

theorem comparison (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    Flexible.Comparison L := by
  intro s e n ℓ hs
  obtain ⟨C,hC⟩ := Intermediate.choose_marked hs
  have hD := marked_source hC hm hc (table1 hm hc).lower
  have h : Situation e n ℓ C := ⟨hm,hc,marked_seedBook_valid,hC,hD⟩
  obtain ⟨S,hl,hu⟩ := combine h.rows
  exact ⟨S,fun b hb hc => by linarith only [hl b hb hc],hu⟩

theorem recognition (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    SmallImage L :=
  Flexible.recognition_of_comparison hm hc (table1 hm hc) (comparison hm hc)

end
end Leech24.Relaxed.Rows
