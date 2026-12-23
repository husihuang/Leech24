import Leech24.GridStrip

/-!
# Exact rational strip certificates, group 4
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

def exact12 : List Piece :=
  [⟨99/4,.p7_3,.direction⟩,
   ⟨105/4,.p7_3p8,.direction⟩,
   ⟨117/4,.p7_3p8,.direction⟩,
   ⟨127/4,.p7_4p9,.direction⟩,
   ⟨133/4,.p7_4p9,.direction⟩,
   ⟨144/4,.p7_6p1,.direction⟩,
   ⟨159/4,.p9_5,.direction⟩,
   ⟨176/4,.p9_5,.direction⟩,
   ⟨210/4,.p9_6p75,.direction⟩,
   ⟨306/4,.p9_10,.direction⟩,
   ⟨416/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed12 : List Piece :=
  [⟨95/4,.p7_3,.direction⟩,
   ⟨100/4,.p7_3,.direction⟩,
   ⟨106/4,.p7_3p8,.direction⟩,
   ⟨116/4,.p7_3p8,.direction⟩,
   ⟨125/4,.p7_4p9,.direction⟩,
   ⟨134/4,.p7_4p9,.direction⟩,
   ⟨147/4,.p7_6p1,.direction⟩,
   ⟨165/4,.p9_5,.direction⟩,
   ⟨179/4,.p9_6p75,.direction⟩,
   ⟨220/4,.p9_6p75,.direction⟩,
   ⟨349/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip12 : Strip where
  band := band12
  first := exact12
  second := relaxed12
  line := valid12
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact13 : List Piece :=
  [⟨98/4,.p7_3,.direction⟩,
   ⟨104/4,.p7_3,.direction⟩,
   ⟨118/4,.p7_3p8,.direction⟩,
   ⟨132/4,.p7_4p9,.direction⟩,
   ⟨146/4,.p7_6p1,.direction⟩,
   ⟨166/4,.p9_5,.direction⟩,
   ⟨189/4,.p9_6p75,.direction⟩,
   ⟨251/4,.p9_6p75,.direction⟩,
   ⟨440/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed13 : List Piece :=
  [⟨93/4,.p7_3,.direction⟩,
   ⟨99/4,.p7_3,.direction⟩,
   ⟨104/4,.p7_3p8,.direction⟩,
   ⟨117/4,.p7_3p8,.direction⟩,
   ⟨130/4,.p7_4p9,.direction⟩,
   ⟨143/4,.p7_6p1,.direction⟩,
   ⟨160/4,.p9_5,.direction⟩,
   ⟨179/4,.p9_5,.direction⟩,
   ⟨230/4,.p9_6p75,.direction⟩,
   ⟨400/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip13 : Strip where
  band := band13
  first := exact13
  second := relaxed13
  line := valid13
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact14 : List Piece :=
  [⟨99/4,.p7_3,.direction⟩,
   ⟨110/4,.p7_3,.direction⟩,
   ⟨128/4,.p7_3p8,.direction⟩,
   ⟨148/4,.p7_4p9,.direction⟩,
   ⟨173/4,.p9_5,.direction⟩,
   ⟨222/4,.p9_6p75,.direction⟩,
   ⟨386/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed14 : List Piece :=
  [⟨94/4,.p7_3,.direction⟩,
   ⟨102/4,.p7_3,.direction⟩,
   ⟨114/4,.p7_3p8,.direction⟩,
   ⟨128/4,.p7_3p8,.direction⟩,
   ⟨148/4,.p7_4p9,.direction⟩,
   ⟨173/4,.p9_5,.direction⟩,
   ⟨223/4,.p9_6p75,.direction⟩,
   ⟨397/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip14 : Strip where
  band := band14
  first := exact14
  second := relaxed14
  line := valid14
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact15 : List Piece :=
  [⟨101/4,.p7_3,.direction⟩,
   ⟨115/4,.p7_3,.direction⟩,
   ⟨135/4,.p7_3p8,.direction⟩,
   ⟨164/4,.p7_6p1,.direction⟩,
   ⟨221/4,.p9_5,.direction⟩,
   ⟨405/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed15 : List Piece :=
  [⟨95/4,.p7_3,.direction⟩,
   ⟨107/4,.p7_3,.direction⟩,
   ⟨129/4,.p7_3p8,.direction⟩,
   ⟨157/4,.p7_4p9,.direction⟩,
   ⟨210/4,.p9_5,.direction⟩,
   ⟨372/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip15 : Strip where
  band := band15
  first := exact15
  second := relaxed15
  line := valid15
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

end
end Leech24.SpectrumGrid
