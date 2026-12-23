import Leech24.FlexibleFrame
import Leech24.RelaxedRecognition
import Leech24.MainReduction

/-!
# Reduction at the enlarged covering radius to the weakened Table 6 bounds
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {L : Submodule ℤ Space} {ρ : ℝ}

theorem Bundle.recognize [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Bundle L s) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (h : DensityData L (rho L)) (hg : Switch.Gap L (8*s))
    {G : Type*} [AddCommGroup G] [Finite G] [Fintype (twoPart G)]
    (p : Projection grid e.N G)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : p.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ) : SmallImage L := by
  have hi : e.index = Nat.card G := p.index
  obtain ⟨hl,hu⟩ := e.index_range h hg
  rw [hi] at hl hu
  obtain ⟨_,U,hU⟩ := relaxed_recognition e.represents hm hc e.exact_grid p hl hu hd hℓ hj e.window
  refine ⟨_,hU,?_⟩
  rw [trace_iso,e.map_eq,e.data.traceH]
  exact e.data.trace_global


variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem alternatives (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (h : DensityData L (rho L)) :
    SmallImage L ∨ ∃ s, ∃ e : Bundle L s, ∃ d ℓ, e.Small d ℓ := by
  obtain ⟨s,hg,⟨e⟩⟩ := frame h hm hc
  obtain ⟨d,ℓ,hd,hr,hdv,hl,he⟩ := e.π₀.card_data grid_even
  rw [e.card_eq] at hdv
  by_cases hj : 20 ≤ d+ℓ
  · exact Or.inl (e.recognize hm hc h hg e.π₀ hd hr hj)
  exact Or.inr ⟨s,e,d,ℓ,hg,hd,hr,hdv,hl,he,by omega⟩

def Comparison (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :=
  ∀ {s} (e : Bundle L s) {d ℓ}, e.Small d ℓ →
    ∃ S : Table.Row → ℝ,
      (∀ b ∈ Table.rows, Table.Covers b (d+ℓ) (8000*s) → b.lower / (100000:ℝ) - 0.002 ≤ S b) ∧
      (∀ b ∈ Table.rows, Table.Covers b (d+ℓ) (8000*s) → S b ≤ b.upper / (100000:ℝ))

theorem recognition_of_comparison (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (h : DensityData L (rho L)) (hC : Comparison L) :
    SmallImage L := by
  rcases alternatives hm hc h with ha|⟨s,e,d,ℓ,hj⟩
  · exact ha
  obtain ⟨S,hl,hu⟩ := hC e hj
  have hh := Table.exclude (t := 8000*s) (loss := 0.002) hj.even
    (by linarith only [e.data.pos]) (by linarith only [e.data.small])
    (by norm_num) S hl hu
  exact False.elim (not_le.mpr (show d+ℓ < 20 by linarith [hj.small]) hh)

end
end Leech24.Extraction.Flexible
