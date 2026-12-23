import Leech24.GridStrip

/-!
# Exact rational strip certificates, group 6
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

def exact20 : List Piece :=
  [⟨120/4,.p7_3,.direction⟩,
   ⟨204/4,.p7_4p9,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def relaxed20 : List Piece :=
  [⟨113/4,.p7_3,.direction⟩,
   ⟨176/4,.p7_3p8,.direction⟩,
   ⟨388/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip20 : Strip where
  band := band20
  first := exact20
  second := relaxed20
  line := valid20
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact21 : List Piece :=
  [⟨127/4,.p7_3,.direction⟩,
   ⟨276/4,.p7_4p9,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def relaxed21 : List Piece :=
  [⟨120/4,.p7_3,.direction⟩,
   ⟨237/4,.p7_4p9,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def strip21 : Strip where
  band := band21
  first := exact21
  second := relaxed21
  line := valid21
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact22 : List Piece :=
  [⟨137/4,.p7_3,.direction⟩,
   ⟨358/4,.p7_4p9,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed22 : List Piece :=
  [⟨130/4,.p7_3,.direction⟩,
   ⟨332/4,.p7_4p9,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def strip22 : Strip where
  band := band22
  first := exact22
  second := relaxed22
  line := valid22
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact23 : List Piece :=
  [⟨122/4,.p7_3,.direction⟩,
   ⟨304/4,.p7_4p9,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def relaxed23 : List Piece :=
  [⟨105/4,.p7_3,.direction⟩,
   ⟨176/4,.p7_3p8,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def strip23 : Strip where
  band := band23
  first := exact23
  second := relaxed23
  line := valid23
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

end
end Leech24.SpectrumGrid
