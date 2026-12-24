import Leech24.PhaseLattice
import Leech24.PhaseTorsion

/-!
# A complete set of representatives and the two-torsion lifts
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem transversal : reps.Transversal lattice where
  mem := in_lattice
  full := full
  add := rep_add
  sub := grid_le
  unique x y h := separate x y (grid_sub_int h)

theorem size : grid.toAddSubgroup.relIndex lattice.toAddSubgroup = 48 := by
  rw [transversal.index,Nat.card_eq_fintype_card,count.1]

theorem faithful : lifts.Faithful := by
  intro e f h
  apply inc_injective
  apply separate
  apply grid_sub_int
  rw [show rep (inc e)-rep (inc f) = (rep (inc e)-lift e)-
    (rep (inc f)-lift f)+(lift e-lift f) by abel]
  exact grid.add_mem (grid.sub_mem (alt e) (alt f)) h

theorem lift_mem (e : H) : lifts.rep e ∈ lattice := by
  change lift e ∈ lattice
  rw [show lift e = rep (inc e) - (rep (inc e) - lift e) by abel]
  exact lattice.sub_mem (in_lattice _) (grid_le (alt _))

theorem all_lifts (v : lattice) :
    (v:Space) + (v:Space) ∈ grid ↔ ∃ e : H, (v:Space)-lift e ∈ grid := by
  constructor
  · intro h
    have hh : read v + read v = 0 := by
      change projection.π v + projection.π v = 0
      rw [← map_add,projection.kernel]
      exact h
    obtain ⟨e,he⟩ := (all_two _).mp hh
    have h₀ := read_mem v
    rw [he] at h₀
    refine ⟨e,?_⟩
    rw [show (v:Space)-lift e = ((v:Space)-rep (inc e))+(rep (inc e)-lift e) by abel]
    exact grid.add_mem h₀ (alt e)
  rintro ⟨e,he⟩
  rw [show (v:Space)+(v:Space) = ((v:Space)-lift e)+((v:Space)-lift e)+(lift e+lift e) by abel]
  exact grid.add_mem (grid.add_mem he he) (lifts.dbl e)

end
end Leech24.PhaseTest
