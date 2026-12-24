import Leech24.PhaseDisks

/-!
# The scalar disks for the untwisted sum
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem part00_0 :
    ([(7,-6),(7,-5),(7,-4),(7,-3),(7,-2)] : List (ℕ × ℤ)).all (verifyEntry 0 0) = true := by
  decide +kernel

private theorem part00_1 :
    ([(7,-1),(7,0),(7,1),(7,2),(7,3)] : List (ℕ × ℤ)).all (verifyEntry 0 0) = true := by
  decide +kernel

private theorem part00_2 :
    ([(7,4),(7,5),(8,-6),(8,-3),(8,0)] : List (ℕ × ℤ)).all (verifyEntry 0 0) = true := by
  decide +kernel

private theorem part00_3 :
    ([(8,3),(9,-6),(9,-4),(9,0),(9,4)] : List (ℕ × ℤ)).all (verifyEntry 0 0) = true := by
  decide +kernel

private theorem part00_4 :
    ([(9,6),(9,12)] : List (ℕ × ℤ)).all (verifyEntry 0 0) = true := by
  decide +kernel

theorem checked00 : keys.all (verifyEntry 0 0) = true := by
  change (([(7,-6),(7,-5),(7,-4),(7,-3),(7,-2)] : List (ℕ × ℤ)) ++
    ([(7,-1),(7,0),(7,1),(7,2),(7,3)] : List (ℕ × ℤ)) ++
    ([(7,4),(7,5),(8,-6),(8,-3),(8,0)] : List (ℕ × ℤ)) ++
    ([(8,3),(9,-6),(9,-4),(9,0),(9,4)] : List (ℕ × ℤ)) ++
    ([(9,6),(9,12)] : List (ℕ × ℤ))).all (verifyEntry 0 0) = true
  simp only [List.all_append,part00_0,part00_1,part00_2,part00_3,part00_4,Bool.and_self]

end
end Leech24.PhaseTest
