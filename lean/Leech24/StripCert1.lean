import Leech24.GridStrip

/-!
# Exact rational strip certificates, group 2
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}
variable {M : Mode}

open Band
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000

def exact4 : List Piece :=
  [⟨112/4,.p7_3p8,.mass⟩,
   ⟨124/4,.p7_4p9,.mass⟩,
   ⟨141/4,.p9_5,.mass⟩,
   ⟨164/4,.p9_5,.mass⟩,
   ⟨189/4,.p9_6p75,.mass⟩,
   ⟨228/4,.p9_10,.mass⟩,
   ⟨347/4,.p9_10,.mass⟩,
   ⟨473/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def relaxed4 : List Piece :=
  [⟨110/4,.p7_3p8,.mass⟩,
   ⟨125/4,.p7_4p9,.mass⟩,
   ⟨142/4,.p9_5,.mass⟩,
   ⟨160/4,.p9_5,.mass⟩,
   ⟨180/4,.p9_6p75,.mass⟩,
   ⟨202/4,.p9_10,.mass⟩,
   ⟨278/4,.p9_10,.mass⟩,
   ⟨353/4,.p9_10,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def strip4 : Strip where
  band := band4
  first := exact4
  second := relaxed4
  line := valid4
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact5 : List Piece :=
  [⟨108/4,.p7_3p8,.mass⟩,
   ⟨122/4,.p7_4p9,.mass⟩,
   ⟨133/4,.p7_6p1,.mass⟩,
   ⟨151/4,.p9_5,.mass⟩,
   ⟨164/4,.p9_6p75,.mass⟩,
   ⟨180/4,.p9_6p75,.mass⟩,
   ⟨200/4,.p9_6p75,.mass⟩,
   ⟨255/4,.p9_10,.mass⟩,
   ⟨344/4,.p9_10,.mass⟩,
   ⟨456/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def relaxed5 : List Piece :=
  [⟨105/4,.p7_3p8,.mass⟩,
   ⟨116/4,.p7_4p9,.mass⟩,
   ⟨124/4,.p7_6p1,.mass⟩,
   ⟨137/4,.p7_6p1,.mass⟩,
   ⟨158/4,.p9_5,.mass⟩,
   ⟨174/4,.p9_6p75,.mass⟩,
   ⟨196/4,.p9_6p75,.mass⟩,
   ⟨248/4,.p9_10,.mass⟩,
   ⟨350/4,.p9_10,.mass⟩,
   ⟨491/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def strip5 : Strip where
  band := band5
  first := exact5
  second := relaxed5
  line := valid5
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact6 : List Piece :=
  [⟨104/4,.p7_3p8,.mass⟩,
   ⟨110/4,.p7_4p9,.mass⟩,
   ⟨121/4,.p7_4p9,.mass⟩,
   ⟨128/4,.p7_6p1,.mass⟩,
   ⟨138/4,.p9_5,.mass⟩,
   ⟨155/4,.p9_5,.mass⟩,
   ⟨165/4,.p9_6p75,.mass⟩,
   ⟨178/4,.p9_6p75,.mass⟩,
   ⟨197/4,.p9_6p75,.mass⟩,
   ⟨235/4,.p9_10,.mass⟩,
   ⟨341/4,.p9_10,.mass⟩,
   ⟨438/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed6 : List Piece :=
  [⟨101/4,.p7_3p8,.mass⟩,
   ⟨109/4,.p7_3p8,.mass⟩,
   ⟨119/4,.p7_4p9,.mass⟩,
   ⟨125/4,.p7_6p1,.mass⟩,
   ⟨135/4,.p7_6p1,.mass⟩,
   ⟨150/4,.p9_5,.mass⟩,
   ⟨159/4,.p9_6p75,.mass⟩,
   ⟨171/4,.p9_6p75,.mass⟩,
   ⟨193/4,.p9_6p75,.mass⟩,
   ⟨228/4,.p9_10,.mass⟩,
   ⟨338/4,.p9_10,.mass⟩,
   ⟨448/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.direction⟩]

def strip6 : Strip where
  band := band6
  first := exact6
  second := relaxed6
  line := valid6
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact7 : List Piece :=
  [⟨99/4,.p7_3p8,.mass⟩,
   ⟨108/4,.p7_3p8,.mass⟩,
   ⟨113/4,.p7_4p9,.mass⟩,
   ⟨120/4,.p7_4p9,.mass⟩,
   ⟨123/4,.p7_6p1,.mass⟩,
   ⟨127/4,.p7_6p1,.mass⟩,
   ⟨134/4,.p7_6p1,.mass⟩,
   ⟨144/4,.p9_5,.mass⟩,
   ⟨160/4,.p9_5,.direction⟩,
   ⟨168/4,.p9_6p75,.direction⟩,
   ⟨178/4,.p9_6p75,.direction⟩,
   ⟨196/4,.p9_6p75,.direction⟩,
   ⟨225/4,.p9_10,.direction⟩,
   ⟨319/4,.p9_10,.direction⟩,
   ⟨376/4,.p9_18,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed7 : List Piece :=
  [⟨96/4,.p7_3p8,.mass⟩,
   ⟨107/4,.p7_3p8,.mass⟩,
   ⟨111/4,.p7_4p9,.mass⟩,
   ⟨119/4,.p7_4p9,.mass⟩,
   ⟨122/4,.p7_6p1,.mass⟩,
   ⟨126/4,.p7_6p1,.mass⟩,
   ⟨133/4,.p7_6p1,.mass⟩,
   ⟨142/4,.p9_5,.mass⟩,
   ⟨156/4,.p9_5,.direction⟩,
   ⟨164/4,.p9_6p75,.direction⟩,
   ⟨174/4,.p9_6p75,.direction⟩,
   ⟨193/4,.p9_6p75,.direction⟩,
   ⟨221/4,.p9_10,.direction⟩,
   ⟨314/4,.p9_10,.direction⟩,
   ⟨378/4,.p9_18,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip7 : Strip where
  band := band7
  first := exact7
  second := relaxed7
  line := valid7
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

end
end Leech24.SpectrumGrid
