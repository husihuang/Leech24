import Leech24.ReflectionTest
import Leech24.ModelGenerators
import Leech24.GolaySigns

/-!
# Proof of preservation on a generating set and on the entire lattice
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

theorem pass_diff : ∀ i, Pass (leechNum 0 0 (unitZ i - unitZ 0)) := by decide +kernel

theorem pass_double : Pass (leechNum 0 0 (unitZ 0 + unitZ 0)) := by decide +kernel

theorem pass_poly : ∀ i, Pass (leechNum 0 (poly i) 0) := by decide +kernel

theorem pass_shift : Pass (leechNum 1 0 (unitZ 0)) := by decide +kernel

theorem U_mem : U ∈ group24 := by
  apply model_aut (u := U) turn_twice
  let M := polynomial_golay.halfLattice.comap
    (U.toLinearEquiv.toLinearMap.restrictScalars ℤ)
  apply model_generation (M := M)
  · intro i
    change U (basisVec i - basisVec 0) ∈ Model polynomialCode
    simpa [basisVec] using (pass_diff i).moves
  · change U (basisVec 0 + basisVec 0) ∈ Model polynomialCode
    simpa [basisVec] using pass_double.moves
  · intro i
    change U (half (poly i)) ∈ Model polynomialCode
    simpa using (pass_poly i).moves
  change U shift ∈ Model polynomialCode
  simpa [shift] using pass_shift.moves

end
end Leech24.Symmetry
