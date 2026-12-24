import Leech24.TraceReduction

/-!
# The exclusion j ≥ 20 for every qualifying frame
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {d ℓ : ℕ}

theorem index_parameter (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (e : Decomposition L s) (hg : Switch.Gap L (8*s))
    (hd : Fintype.card (twoPart e.group) = 2^d) (hr : e.π₀.lifts.radical.card = 2^ℓ) :
    20 ≤ d+ℓ := by
  obtain ⟨d',ℓ',hd',hr',hdv,hl,he⟩ := e.π₀.card_data grid_even
  have hp : Function.Injective (fun n : ℕ => (2:ℕ)^n) :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  have hde : d' = d := hp (hd'.symm.trans hd)
  have hre : ℓ' = ℓ := hp (hr'.symm.trans hr)
  subst d' ℓ'
  rw [e.card_eq] at hdv
  by_contra! hj
  have hs : e.Small d ℓ := ⟨hg,hd,hr,hdv,hl,he,by omega⟩
  obtain ⟨S,hlo,hhi⟩ := Rows.comparison hm hc (Tiling.bound hm hc) e hs
  exact hj.not_ge (Table.exclude (t := 8000*s) (loss := 0) hs.even
    (by linarith only [e.data.pos]) (by linarith only [e.data.small])
    (by norm_num) S (by simpa using hlo) hhi)

theorem parameter_exists (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (e : Decomposition L s) (hg : Switch.Gap L (8*s)) :
    ∃ d ℓ : ℕ, Fintype.card (twoPart e.group) = 2^d ∧ e.π₀.lifts.radical.card = 2^ℓ ∧
      (d+ℓ)%2 = 0 ∧ 20 ≤ d+ℓ := by
  obtain ⟨d,ℓ,hd,hr,_,_,he⟩ := e.π₀.card_data grid_even
  exact ⟨d,ℓ,hd,hr,he,index_parameter hm hc e hg hd hr⟩

end
end Leech24.Extraction
