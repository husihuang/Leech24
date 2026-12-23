import Leech24.GridStrip

/-!
# Exact rational strip certificates, group 1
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

def exact0 : List Piece :=
  [⟨117/4,.p7_3p8,.mass⟩,
   ⟨148/4,.p9_5,.mass⟩,
   ⟨179/4,.p9_6p75,.mass⟩,
   ⟨234/4,.p9_10,.mass⟩,
   ⟨359/4,.p9_10,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def relaxed0 : List Piece :=
  [⟨117/4,.p7_3p8,.mass⟩,
   ⟨148/4,.p9_5,.mass⟩,
   ⟨180/4,.p9_6p75,.mass⟩,
   ⟨244/4,.p9_10,.mass⟩,
   ⟨364/4,.p9_10,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def strip0 : Strip where
  band := band0
  first := exact0
  second := relaxed0
  line := valid0
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact1 : List Piece :=
  [⟨116/4,.p7_3p8,.mass⟩,
   ⟨141/4,.p9_5,.mass⟩,
   ⟨167/4,.p9_5,.mass⟩,
   ⟨211/4,.p9_6p75,.mass⟩,
   ⟨325/4,.p9_10,.mass⟩,
   ⟨439/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def relaxed1 : List Piece :=
  [⟨115/4,.p7_3p8,.mass⟩,
   ⟨139/4,.p9_5,.mass⟩,
   ⟨164/4,.p9_6p75,.mass⟩,
   ⟨207/4,.p9_6p75,.mass⟩,
   ⟨321/4,.p9_10,.mass⟩,
   ⟨445/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def strip1 : Strip where
  band := band1
  first := exact1
  second := relaxed1
  line := valid1
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact2 : List Piece :=
  [⟨114/4,.p7_3p8,.mass⟩,
   ⟨133/4,.p9_5,.mass⟩,
   ⟨165/4,.p9_5,.mass⟩,
   ⟨207/4,.p9_6p75,.mass⟩,
   ⟨305/4,.p9_10,.mass⟩,
   ⟨372/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def relaxed2 : List Piece :=
  [⟨114/4,.p7_3p8,.mass⟩,
   ⟨133/4,.p7_6p1,.mass⟩,
   ⟨163/4,.p9_5,.mass⟩,
   ⟨204/4,.p9_6p75,.mass⟩,
   ⟨303/4,.p9_10,.mass⟩,
   ⟨383/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def strip2 : Strip where
  band := band2
  first := exact2
  second := relaxed2
  line := valid2
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact3 : List Piece :=
  [⟨113/4,.p7_3p8,.mass⟩,
   ⟨127/4,.p7_6p1,.mass⟩,
   ⟨151/4,.p9_5,.mass⟩,
   ⟨172/4,.p9_6p75,.mass⟩,
   ⟨206/4,.p9_6p75,.mass⟩,
   ⟨293/4,.p9_10,.mass⟩,
   ⟨350/4,.p9_10,.mass⟩,
   ⟨490/4,.p9_18,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def relaxed3 : List Piece :=
  [⟨113/4,.p7_3p8,.mass⟩,
   ⟨127/4,.p7_6p1,.mass⟩,
   ⟨151/4,.p9_5,.mass⟩,
   ⟨172/4,.p9_6p75,.mass⟩,
   ⟨202/4,.p9_6p75,.mass⟩,
   ⟨287/4,.p9_10,.mass⟩,
   ⟨356/4,.p9_10,.mass⟩,
   ⟨0,.p9_18,.mass⟩]

def strip3 : Strip where
  band := band3
  first := exact3
  second := relaxed3
  line := valid3
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

end
end Leech24.SpectrumGrid
