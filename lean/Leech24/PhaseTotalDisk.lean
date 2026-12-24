import Leech24.PhaseDisks
import Leech24.PhaseBoxProduct

/-!
# A total disk for each signed experiment
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Enclose

def component (t : Test) (j : ℕ) (x : X) (i : Ax) :=
  oneSum t j (level i) (num x i)

def whole (t : Test) (j : ℕ) (x : X) := ∏ i, component t j x i

def productDisk (t : Test) (j : ℕ) (x : X) :=
  diskProduct 24 (fun i => record t j (level i) (num x i))

def totalDisk (t : Test) :=
  addX (fun x => (productDisk t 0 x).add (productDisk t 1 x))

def bounded (t : Test) (low high : ℤ) :=
  let disk := totalDisk t
  decide (low*Enclose.scale < disk.center.x-disk.err ∧
    disk.center.x+disk.err < high*Enclose.scale)

end
end Leech24.PhaseTest
