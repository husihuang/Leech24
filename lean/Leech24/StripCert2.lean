import Leech24.GridStrip

/-!
# Exact rational strip certificates, group 3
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

def exact8 : List Piece :=
  [⟨94/4,.p7_3,.direction⟩,
   ⟨99/4,.p7_3p8,.direction⟩,
   ⟨108/4,.p7_3p8,.direction⟩,
   ⟨110/4,.p7_4p9,.direction⟩,
   ⟨114/4,.p7_4p9,.direction⟩,
   ⟨121/4,.p7_4p9,.direction⟩,
   ⟨122/4,.p7_6p1,.direction⟩,
   ⟨124/4,.p7_6p1,.direction⟩,
   ⟨127/4,.p7_6p1,.direction⟩,
   ⟨132/4,.p7_6p1,.direction⟩,
   ⟨138/4,.p9_5,.direction⟩,
   ⟨149/4,.p9_5,.direction⟩,
   ⟨162/4,.p9_5,.direction⟩,
   ⟨170/4,.p9_6p75,.direction⟩,
   ⟨180/4,.p9_6p75,.direction⟩,
   ⟨200/4,.p9_6p75,.direction⟩,
   ⟨239/4,.p9_10,.direction⟩,
   ⟨351/4,.p9_10,.direction⟩,
   ⟨475/4,.p9_18,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed8 : List Piece :=
  [⟨93/4,.p7_3,.direction⟩,
   ⟨96/4,.p7_3p8,.direction⟩,
   ⟨103/4,.p7_3p8,.direction⟩,
   ⟨107/4,.p7_3p8,.direction⟩,
   ⟨108/4,.p7_4p9,.direction⟩,
   ⟨110/4,.p7_4p9,.direction⟩,
   ⟨114/4,.p7_4p9,.direction⟩,
   ⟨121/4,.p7_4p9,.direction⟩,
   ⟨123/4,.p7_6p1,.direction⟩,
   ⟨126/4,.p7_6p1,.direction⟩,
   ⟨131/4,.p7_6p1,.direction⟩,
   ⟨138/4,.p7_6p1,.direction⟩,
   ⟨149/4,.p9_5,.direction⟩,
   ⟨158/4,.p9_5,.direction⟩,
   ⟨166/4,.p9_6p75,.direction⟩,
   ⟨176/4,.p9_6p75,.direction⟩,
   ⟨197/4,.p9_6p75,.direction⟩,
   ⟨235/4,.p9_10,.direction⟩,
   ⟨356/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip8 : Strip where
  band := band8
  first := exact8
  second := relaxed8
  line := valid8
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact9 : List Piece :=
  [⟨96/4,.p7_3,.direction⟩,
   ⟨102/4,.p7_3p8,.direction⟩,
   ⟨109/4,.p7_3p8,.direction⟩,
   ⟨110/4,.p7_4p9,.direction⟩,
   ⟨113/4,.p7_4p9,.direction⟩,
   ⟨119/4,.p7_4p9,.direction⟩,
   ⟨123/4,.p7_4p9,.direction⟩,
   ⟨125/4,.p7_6p1,.direction⟩,
   ⟨128/4,.p7_6p1,.direction⟩,
   ⟨133/4,.p7_6p1,.direction⟩,
   ⟨139/4,.p7_6p1,.direction⟩,
   ⟨149/4,.p9_5,.direction⟩,
   ⟨164/4,.p9_5,.direction⟩,
   ⟨172/4,.p9_6p75,.direction⟩,
   ⟨185/4,.p9_6p75,.direction⟩,
   ⟨205/4,.p9_6p75,.direction⟩,
   ⟨257/4,.p9_10,.direction⟩,
   ⟨359/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed9 : List Piece :=
  [⟨95/4,.p7_3,.direction⟩,
   ⟨98/4,.p7_3p8,.direction⟩,
   ⟨105/4,.p7_3p8,.direction⟩,
   ⟨109/4,.p7_3p8,.direction⟩,
   ⟨110/4,.p7_4p9,.direction⟩,
   ⟨113/4,.p7_4p9,.direction⟩,
   ⟨119/4,.p7_4p9,.direction⟩,
   ⟨123/4,.p7_4p9,.direction⟩,
   ⟨125/4,.p7_6p1,.direction⟩,
   ⟨129/4,.p7_6p1,.direction⟩,
   ⟨135/4,.p7_6p1,.direction⟩,
   ⟨142/4,.p9_5,.direction⟩,
   ⟨154/4,.p9_5,.direction⟩,
   ⟨160/4,.p9_5,.direction⟩,
   ⟨168/4,.p9_6p75,.direction⟩,
   ⟨178/4,.p9_6p75,.direction⟩,
   ⟨201/4,.p9_6p75,.direction⟩,
   ⟨250/4,.p9_10,.direction⟩,
   ⟨364/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip9 : Strip where
  band := band9
  first := exact9
  second := relaxed9
  line := valid9
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact10 : List Piece :=
  [⟨97/4,.p7_3,.direction⟩,
   ⟨102/4,.p7_3p8,.direction⟩,
   ⟨111/4,.p7_3p8,.direction⟩,
   ⟨114/4,.p7_4p9,.direction⟩,
   ⟨120/4,.p7_4p9,.direction⟩,
   ⟨125/4,.p7_4p9,.direction⟩,
   ⟨128/4,.p7_6p1,.direction⟩,
   ⟨133/4,.p7_6p1,.direction⟩,
   ⟨141/4,.p7_6p1,.direction⟩,
   ⟨152/4,.p9_5,.direction⟩,
   ⟨166/4,.p9_5,.direction⟩,
   ⟨175/4,.p9_6p75,.direction⟩,
   ⟨193/4,.p9_6p75,.direction⟩,
   ⟨215/4,.p9_10,.direction⟩,
   ⟨296/4,.p9_10,.direction⟩,
   ⟨374/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed10 : List Piece :=
  [⟨96/4,.p7_3,.direction⟩,
   ⟨99/4,.p7_3p8,.direction⟩,
   ⟨106/4,.p7_3p8,.direction⟩,
   ⟨111/4,.p7_3p8,.direction⟩,
   ⟨114/4,.p7_4p9,.direction⟩,
   ⟨120/4,.p7_4p9,.direction⟩,
   ⟨126/4,.p7_4p9,.direction⟩,
   ⟨130/4,.p7_6p1,.direction⟩,
   ⟨137/4,.p7_6p1,.direction⟩,
   ⟨144/4,.p9_5,.direction⟩,
   ⟨157/4,.p9_5,.direction⟩,
   ⟨163/4,.p9_6p75,.direction⟩,
   ⟨172/4,.p9_6p75,.direction⟩,
   ⟨187/4,.p9_6p75,.direction⟩,
   ⟨206/4,.p9_6p75,.direction⟩,
   ⟨271/4,.p9_10,.direction⟩,
   ⟨381/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip10 : Strip where
  band := band10
  first := exact10
  second := relaxed10
  line := valid10
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact11 : List Piece :=
  [⟨99/4,.p7_3,.direction⟩,
   ⟨106/4,.p7_3p8,.direction⟩,
   ⟨114/4,.p7_3p8,.direction⟩,
   ⟨120/4,.p7_4p9,.direction⟩,
   ⟨128/4,.p7_4p9,.direction⟩,
   ⟨133/4,.p7_6p1,.direction⟩,
   ⟨141/4,.p7_6p1,.direction⟩,
   ⟨151/4,.p9_5,.direction⟩,
   ⟨168/4,.p9_5,.direction⟩,
   ⟨179/4,.p9_6p75,.direction⟩,
   ⟨209/4,.p9_6p75,.direction⟩,
   ⟨288/4,.p9_10,.direction⟩,
   ⟨395/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed11 : List Piece :=
  [⟨96/4,.p7_3,.direction⟩,
   ⟨98/4,.p7_3,.direction⟩,
   ⟨102/4,.p7_3p8,.direction⟩,
   ⟨111/4,.p7_3p8,.direction⟩,
   ⟨114/4,.p7_3p8,.direction⟩,
   ⟨120/4,.p7_4p9,.direction⟩,
   ⟨129/4,.p7_4p9,.direction⟩,
   ⟨135/4,.p7_6p1,.direction⟩,
   ⟨146/4,.p7_6p1,.direction⟩,
   ⟨160/4,.p9_5,.direction⟩,
   ⟨168/4,.p9_6p75,.direction⟩,
   ⟨180/4,.p9_6p75,.direction⟩,
   ⟨214/4,.p9_6p75,.direction⟩,
   ⟨313/4,.p9_10,.direction⟩,
   ⟨423/4,.p9_18,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip11 : Strip where
  band := band11
  first := exact11
  second := relaxed11
  line := valid11
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

end
end Leech24.SpectrumGrid
