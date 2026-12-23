import Leech24.PriceTable

/-!
# Eight instances of the average formula (C7)
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

set_option maxHeartbeats 1600000 in
theorem mean_p7_3 (d : Ax → ℝ) :
    theory 4 7 Symmetry.data7 Cert7_3.form d = (price .p7_3).real.value d := by
  norm_num [theory,componentMean,expected,Symmetry.data7,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert7_3.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p7_3p8 (d : Ax → ℝ) :
    theory 4 7 Symmetry.data7 Cert7_3p8.form d = (price .p7_3p8).real.value d := by
  norm_num [theory,componentMean,expected,Symmetry.data7,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert7_3p8.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p7_4p9 (d : Ax → ℝ) :
    theory 4 7 Symmetry.data7 Cert7_4p9.form d = (price .p7_4p9).real.value d := by
  norm_num [theory,componentMean,expected,Symmetry.data7,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert7_4p9.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p7_6p1 (d : Ax → ℝ) :
    theory 4 7 Symmetry.data7 Cert7_6p1.form d = (price .p7_6p1).real.value d := by
  norm_num [theory,componentMean,expected,Symmetry.data7,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert7_6p1.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p9_5 (d : Ax → ℝ) :
    theory 3 9 data9 Cert9_5.form d = (price .p9_5).real.value d := by
  norm_num [theory,componentMean,expected,data9,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert9_5.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p9_6p75 (d : Ax → ℝ) :
    theory 3 9 data9 Cert9_6p75.form d = (price .p9_6p75).real.value d := by
  norm_num [theory,componentMean,expected,data9,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert9_6p75.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p9_10 (d : Ax → ℝ) :
    theory 3 9 data9 Cert9_10.form d = (price .p9_10).real.value d := by
  norm_num [theory,componentMean,expected,data9,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert9_10.form,price,Row.real,Charge.value,varD]
  ring

set_option maxHeartbeats 1600000 in
theorem mean_p9_18 (d : Ax → ℝ) :
    theory 3 9 data9 Cert9_18.form d = (price .p9_18).real.value d := by
  norm_num [theory,componentMean,expected,data9,Sample.den,Triplet.toData,Data.p2,Data.p3,Data.p4,
    kSecond,kThird,kPair,kFourth,cThree,cFour,alpha,Cert9_18.form,price,Row.real,Charge.value,varD]
  ring

end
end Leech24.SpectrumGrid
