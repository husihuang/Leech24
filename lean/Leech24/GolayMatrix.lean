import Leech24.ModelMetric
import Mathlib.Data.Matrix.Mul

/-!
# A systematic generator for the standard extended Golay code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Standard
open Matrix
open scoped Matrix

abbrev Idx := Fin 12
abbrev Block := Idx → ZMod 2
abbrev Mat := Matrix Idx Idx (ZMod 2)

def rowBits : Idx → ℕ := ![2787,3526,367,734,1468,2459,2870,3692,1595,3733,1993,3441]

def mat : Mat := Matrix.of fun i j => if (rowBits i).testBit j.val then 1 else 0
def blockSupp (x : Block) := Finset.univ.filter fun i => x i ≠ 0
def mass (x : Block) := (blockSupp x).card

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

theorem row_size : ∀ i, mass (mat.row i) = 7 := by decide +kernel
theorem col_size : ∀ i, mass (matᵀ.row i) = 7 := by decide +kernel

theorem two_rows : ∀ i j, i ≠ j → 6 ≤ mass (mat.row i + mat.row j) := by decide +kernel

theorem pair_test : ∀ i j, (mat*matᵀ) i j = (1:Mat) i j := by decide +kernel

theorem inverse : mat*matᵀ = 1 := Matrix.ext fun i j => pair_test i j

theorem all_test : ∀ i, ((1:Block) ᵥ* mat) i = 1 := by decide +kernel

theorem all_vec : (1:Block) ᵥ* mat = 1 := funext all_test

end Standard

end
end Leech24.Frame
