import Leech24.ScoreMean

/-!
# Exact coefficient identities for the two nine-cycle certificates used in the main proof
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

open Cycles
variable [NeZero n] {f : Fin n → ℝ} {e : Fin n}

set_option maxHeartbeats 1600000 in
theorem mean9_10 (d : Ax → ℝ) :
    theory 3 9 data9 Cert9_10.form d = charge10.value d := by
  norm_num [theory,componentMean,expected,data9,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert9_10.form,charge10,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean9_18 (d : Ax → ℝ) :
    theory 3 9 data9 Cert9_18.form d = charge18.value d := by
  norm_num [theory,componentMean,expected,data9,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert9_18.form,charge18,Charge.value,varD]
  ring

theorem equation_C7 {U : Space ≃L[ℝ] Space} (S : Strain U) (r : Row9) :
    averageCharge S r = r.mean.value S.δ := by
  rw [averageCharge,check9.charge S hole9.hole hole9.metric]
  cases r
  · exact mean9_10 _
  exact mean9_18 _

end
end Leech24.Symmetry
