import Leech24.MainReduction
import Leech24.FlexibleBounds

/-!
# A grid presentation independent of the choice of regime
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {L : Submodule ℤ Space} {ρ : ℝ}

structure Bundle (L : Submodule ℤ Space) (s : ℝ) where
  f : Ax → Space
  t : Ax → ℝ
  data : Bounds f t s
  grid_eq : ExactGrid (preimage L data.map)

namespace Bundle

variable (e : Bundle L s)
def P := e.data.map
def N := preimage L e.P

theorem represents : Represents e.N e.P L := preimage_iff _ _
theorem exact_grid : ExactGrid e.N := e.grid_eq
theorem window : MetricWindow e.P.toLinearMap := e.data.window
theorem map_eq : e.P.toLinearMap = synth e.f := rfl

instance [DiscreteTopology L] : DiscreteTopology e.N := by
  unfold N preimage
  infer_instance

instance [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ e.N := by
  unfold N preimage
  infer_instance

end Bundle


namespace Bundle
variable [DiscreteTopology L] [IsZLattice ℝ L] (e : Bundle L s)

def index := grid.toAddSubgroup.relIndex e.N.toAddSubgroup

theorem index_eq : (e.index : ℝ) = 8192 * rho L * |LinearMap.det e.P.toLinearMap| := by
  have hi := ZLattice.covolume_div_covolume_eq_relIndex' grid e.N e.exact_grid.sub
  rw [grid_vol] at hi
  have hv := frame_volume L e.P
  change ZLattice.covolume L = 4096*|LinearMap.det e.P.toLinearMap| * ZLattice.covolume e.N at hv
  have hn := (ZLattice.covolume_pos e.N MeasureTheory.volume).ne'
  have hl := (ZLattice.covolume_pos L MeasureTheory.volume).ne'
  rw [index,← hi,rho]
  field_simp
  linarith only [hv]

theorem index_range (h : DensityData L (rho L)) (hg : Switch.Gap L (8*s)) :
    6144 < e.index ∧ e.index < 10240 := by
  have ha : (6144:ℝ) < (e.index:ℝ) ∧ (e.index:ℝ) < 10240 := by
    rw [e.index_eq,e.map_eq]
    exact e.data.index_bounds h hg
  exact_mod_cast ha

end Bundle


namespace Bundle
variable (e : Bundle L s)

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

end Bundle

end
end Leech24.Extraction.Flexible
