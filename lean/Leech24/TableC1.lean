import Leech24.CycleOrbits
import Leech24.AllSupports7
import Leech24.AllSupports9

/-!
# Exact numbers of vertices and dihedral orbits in Table C1
-/
namespace Leech24.Cycles.Vertices
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n : ℕ} [NeZero n] {i j : Fin n} {p q r : Fin n → ℝ}
  {x y z : Fin n → ℤ} {V W : Ray n} {a b t : ℝ} {X : Atlas n} {u v : Turn n}

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem antichain7 : Antichain atlas7 := by decide +kernel
theorem zeros7 : Vanishes atlas7 := by decide +kernel
theorem numbers7 : atlas7.rays.toFinset.card = 12 ∧
    (∑ z ∈ atlas7.rays.toFinset, (orbit z).card) = 92 := by decide +kernel

theorem antichain9 : Antichain atlas9 := by decide +kernel
theorem zeros9 : Vanishes atlas9 := by decide +kernel
theorem numbers9 : atlas9.rays.toFinset.card = 31 ∧
    (∑ z ∈ atlas9.rays.toFinset, (orbit z).card) = 355 := by decide +kernel

theorem table_C1 :
    ((poly 7).extremePoints ℝ).ncard = 92 ∧ (orbits 7).ncard = 12 ∧
    ((poly 9).extremePoints ℝ).ncard = 355 ∧ (orbits 9).ncard = 31 := by
  rw [vertex_count antichain7 zeros7,orbit_count antichain7 zeros7,
    vertex_count antichain9 zeros9,orbit_count antichain9 zeros9]
  exact ⟨numbers7.2,numbers7.1,numbers9.2,numbers9.1⟩

end
end Leech24.Cycles.Vertices
