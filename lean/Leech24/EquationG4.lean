import Leech24.NearGeometricCells

/-!
# The lower angular inequality (G4) without any auxiliary geometric hypotheses
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open Dirichlet Metric Filter
open scoped Topology
variable {k m : Orbit L} {a₁ a₂ : Node}

open Lifted
variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem equation_G4 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    ZLattice.covolume L * (1 - τ*Real.log (1.282678 / ZLattice.covolume L) - 12*τ*Real.log fac) <
    1.001 * edgeTotal L := by
  letI := orbit_exists hc
  letI := v_suitable.prob
  letI := e_suitable.prob
  let C := allCells hm
  have hd : C.D = ZLattice.covolume L := mini_total hc
  have he := C.radial
    (w := corners) (ν := refLaw (Fin 24) 12 (1/2)) (η := refLaw (Fin 23) (23/2) (2/3))
    (poly_real hm) v_trace e_trace (actual_v hm) (actual_e hm)
  rw [hd] at he
  exact he

end
end Leech24.Tiling.Near
