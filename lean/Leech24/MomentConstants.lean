import Leech24.DifferenceMoment

/-!
# Constants for the second, third and two independent fourth moments in (C6)
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

def alpha : ℝ := ((2*299-1)/24+1/2)/(299+2)
def cThree : ℝ := 8/(24*26*28)*24^2/(23*22)
def cFour : ℝ := (48/(24*26*28*30))/((23/24)^4+23/24^4-alpha*(23/24)^2)
def kSecond (d : Ax → ℝ) := specPow d 2 / 299
def kThird (d : Ax → ℝ) := cThree * specPow d 3
def kFourth (d : Ax → ℝ) := cFour * (specPow d 4 - alpha * specPow d 2 ^2)
def kPair (d : Ax → ℝ) := specPow d 2 ^2 / (299*301) - alpha * kFourth d / 3

def axisValue (n : ℕ) : ℝ := (23/24)^n + 23 * (-1/24)^n

theorem k2_single (d : Ax → ℝ) : m₂ d = kSecond d * (23/24) := by
  unfold m₂ kSecond
  ring

theorem k3_single (d : Ax → ℝ) : m₃ d = kThird d * axisValue 3 := by
  unfold m₃ kThird cThree axisValue
  ring

theorem k4_single (d : Ax → ℝ) :
    m₄ d = 3*kPair d*(23/24)^2 + kFourth d * axisValue 4 := by
  norm_num [m₄,kPair,kFourth,cFour,alpha,axisValue]
  ring

theorem k4_double (d : Ax → ℝ) : offValue d = 12*kPair d + 2*kFourth d := by
  norm_num [offValue,m₂₂,m₂₁,m₄,kPair,kFourth,cFour,alpha]
  ring

theorem k4_formula (d : Ax → ℝ) (p₂ p₄ : ℝ) :
    3*kPair d*p₂^2 + kFourth d*p₄ =
      3*specPow d 2^2*p₂^2/(299*(299+2)) +
      cFour*(specPow d 4 - alpha*specPow d 2^2)*(p₄-alpha*p₂^2) := by
  unfold kPair kFourth
  ring

end
end Leech24.Symmetry
