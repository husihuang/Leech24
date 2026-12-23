import Leech24.SkewBand

/-!
# An exact directional test for the second interval
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

namespace Band

def band1 : Band := ⟨1,21/20,12261/10000,-4239/5000,⟨-5993/2045600,70609/511400,43199/255700,-50⟩⟩

theorem valid1 : band1.valid = true := by decide +kernel

end Band

end
end Leech24.Rigidity
