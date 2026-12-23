import Leech24.ChargeWindow

/-!
# The four endpoint comparisons of Table C6
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

variable {l u c X Y p r₀ : ℝ}

variable {J L₀ : ℝ}

open Charge

def charge10 : Charge := ⟨
  26841/100000,
  351422661/119600000,
  1300731832838993/2626348725000000,
  -93698976353/111168200000,
  1562979268599277/819420802200000000⟩

set_option maxHeartbeats 900000 in
theorem charge10_tests : charge10.Window 23 29.8 := by
  constructor <;> norm_num [charge10,floorD,eta,B,H,pairSq]

set_option maxHeartbeats 900000 in
theorem charge10_ends :
    charge10.endpoint 23 < 7.086 ∧ charge10.endpoint 29.8 < 9.841 := by
  norm_num [charge10,endpoint,Charge.envelope,fixed,B,eta,H,pairSq]

def charge18 : Charge := ⟨
  18069/25000,
  7215719379/1554800000,
  589027620566357/1500770700000000,
  -982358686519/1334018400000,
  6040961966603/6401725017187500⟩

set_option maxHeartbeats 900000 in
theorem charge18_tests : charge18.Window 29.8 34.4 := by
  constructor <;> norm_num [charge18,floorD,eta,B,H,pairSq]

set_option maxHeartbeats 900000 in
theorem charge18_ends :
    charge18.endpoint 29.8 < 13.622 ∧ charge18.endpoint 34.4 < 16.642 := by
  norm_num [charge18,endpoint,Charge.envelope,fixed,B,eta,H,pairSq]

end
end Leech24.Rigidity
