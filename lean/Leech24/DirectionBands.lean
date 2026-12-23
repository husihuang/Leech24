import Leech24.SkewCheck1

/-!
# Kernel checks of the rational skewness tests on the remaining intervals
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

namespace Band

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

def band0 : Band := ⟨0,1,1,-1,⟨0,0,0,0⟩⟩

theorem valid0 : band0.valid = true := by decide +kernel

def band2 : Band := ⟨21/20,11/10,12437/10000,-8413/10000,⟨-250997/87069180,2923171/21767295,4404502/21767295,-50⟩⟩

theorem valid2 : band2.valid = true := by decide +kernel

def band3 : Band := ⟨11/10,23/20,6313/5000,-8351/10000,⟨-151887/53516240,1706181/13379060,1563861/6689530,-49⟩⟩

theorem valid3 : band3.valid = true := by decide +kernel

def band4 : Band := ⟨23/20,6/5,12827/10000,-518/625,⟨-3977841/1430111080,43964583/357527770,48784323/178763885,-49⟩⟩

theorem valid4 : band4.valid = true := by decide +kernel

def band5 : Band := ⟨6/5,5/4,13043/10000,-8229/10000,⟨-1613/591240,8537/73905,22844/73905,-48⟩⟩

theorem valid5 : band5.valid = true := by decide +kernel

def band6 : Band := ⟨5/4,13/10,3319/2500,-8171/10000,⟨-3443/1294775,142372/1294775,460336/1294775,-48⟩⟩

theorem valid6 : band6.valid = true := by decide +kernel

def band7 : Band := ⟨13/10,27/20,13529/10000,-4057/5000,⟨-4307/1668190,86522/834095,339464/834095,-48⟩⟩

theorem valid7 : band7.valid = true := by decide +kernel

def band8 : Band := ⟨27/20,7/5,3451/2500,-8061/10000,⟨-7195/2867304,22639/238942,162737/358413,-47⟩⟩

theorem valid8 : band8.valid = true := by decide +kernel

def band9 : Band := ⟨7/5,29/20,7053/5000,-1001/1250,⟨-33035/13689856,297727/3422464,884237/1711232,-47⟩⟩

theorem valid9 : band9.valid = true := by decide +kernel

def band10 : Band := ⟨29/20,3/2,7219/5000,-7961/10000,⟨-1195659/514790780,1407771/18385385,10554102/18385385,-46⟩⟩

theorem valid10 : band10.valid = true := by decide +kernel

def band11 : Band := ⟨3/2,31/20,14807/10000,-1583/2000,⟨-393/178600,2979/44650,14559/22325,-46⟩⟩

theorem valid11 : band11.valid = true := by decide +kernel

def band12 : Band := ⟨31/20,8/5,761/500,-492/625,⟨-40293/19560140,270819/4890035,3624678/4890035,-46⟩⟩

theorem valid12 : band12.valid = true := by decide +kernel

def band13 : Band := ⟨8/5,33/20,15687/10000,-7837/10000,⟨-1571/815980,33787/815980,672619/815980,-45⟩⟩

theorem valid13 : band13.valid = true := by decide +kernel

def band14 : Band := ⟨33/20,17/10,811/500,-1951/2500,⟨-149141/85759320,565363/21439830,10083503/10719915,-45⟩⟩

theorem valid14 : band14.valid = true := by decide +kernel

def band15 : Band := ⟨17/10,7/4,16837/10000,-3891/5000,⟨-68929/44286260,94427/11071565,11645474/11071565,-44⟩⟩

theorem valid15 : band15.valid = true := by decide +kernel

def band16 : Band := ⟨7/4,9/5,17559/10000,-1941/2500,⟨-8389/6458050,-39626/3229025,3909028/3229025,-44⟩⟩

theorem valid16 : band16.valid = true := by decide +kernel

def band17 : Band := ⟨9/5,37/20,9209/5000,-1939/2500,⟨-37/37520,-151/4020,2819/2010,-44⟩⟩

theorem valid17 : band17.valid = true := by decide +kernel

def band18 : Band := ⟨37/20,19/10,9733/5000,-3893/5000,⟨-343923/521700920,-8746971/130425230,104285049/65212615,-43⟩⟩

theorem valid18 : band18.valid = true := by decide +kernel

def band19 : Band := ⟨19/10,39/20,20767/10000,-3917/5000,⟨-20787/115094320,-3043599/28773580,27189681/14386790,-43⟩⟩

theorem valid19 : band19.valid = true := by decide +kernel

def band20 : Band := ⟨39/20,2,22443/10000,-7929/10000,⟨1579/4439364,-168941/1109841,2453878/1109841,-42⟩⟩

theorem valid20 : band20.valid = true := by decide +kernel

def band21 : Band := ⟨2,41/20,12339/5000,-2019/2500,⟨1/848,-58/265,287/106,-42⟩⟩

theorem valid21 : band21.valid = true := by decide +kernel

def band22 : Band := ⟨41/20,21/10,1113/400,-333/400,⟨65731/27935164,-2192069/6983791,23836582/6983791,-42⟩⟩

theorem valid22 : band22.valid = true := by decide +kernel

def band23 : Band := ⟨21/10,23/10,32623/10000,-101/100,⟨24263/6111120,-684229/1527780,3344851/763890,-41⟩⟩

theorem valid23 : band23.valid = true := by decide +kernel

end Band

end
end Leech24.Rigidity
