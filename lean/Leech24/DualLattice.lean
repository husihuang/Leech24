import Leech24.MainReduction
import Leech24.Weight

/-!
# Dual lattices and the index of a reversed inclusion
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}

def recip (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :=
  realization (dual_realization L).choose

instance (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (recip L) := by unfold recip; infer_instance

instance (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (recip L) := by unfold recip; infer_instance

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem recip_iff : x ∈ recip L ↔ Dual L x := by
  change x ∈ ((recip L) : Set Space) ↔ _
  rw [show (recip L : Set Space) = dualSet L from (dual_realization L).choose_spec.1]
  rfl

theorem recip_vol (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (recip L) = (ZLattice.covolume L)⁻¹ :=
  (dual_realization L).choose_spec.2

variable [DiscreteTopology H] [IsZLattice ℝ H]

theorem recip_le (h : L ≤ H) : recip H ≤ recip L :=
  fun _ hx => recip_iff.mpr fun y hy => recip_iff.mp hx y (h hy)

theorem recip_index (h : L ≤ H) :
    (recip H).toAddSubgroup.relIndex (recip L).toAddSubgroup =
      L.toAddSubgroup.relIndex H.toAddSubgroup := by
  have he := ZLattice.covolume_div_covolume_eq_relIndex' _ _ (recip_le h)
  rw [recip_vol,recip_vol,inv_div_inv,ZLattice.covolume_div_covolume_eq_relIndex' _ _ h] at he
  exact_mod_cast he.symm

def labels (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    Projection (twice L) L Word :=
  modTwo ((Module.finBasis ℤ L).reindex (finCongr (show finrank ℤ L = 24 by
    rw [ZLattice.rank ℝ]; simp [Space,Ax])))

end
end Leech24.Intermediate
