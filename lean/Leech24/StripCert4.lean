import Leech24.GridStrip

/-!
# Exact rational strip certificates, group 5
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

def exact16 : List Piece :=
  [⟨103/4,.p7_3,.direction⟩,
   ⟨124/4,.p7_3p8,.direction⟩,
   ⟨161/4,.p7_4p9,.direction⟩,
   ⟨237/4,.p9_5,.direction⟩,
   ⟨484/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def relaxed16 : List Piece :=
  [⟨97/4,.p7_3,.direction⟩,
   ⟨114/4,.p7_3,.direction⟩,
   ⟨142/4,.p7_3p8,.direction⟩,
   ⟨191/4,.p7_6p1,.direction⟩,
   ⟨315/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip16 : Strip where
  band := band16
  first := exact16
  second := relaxed16
  line := valid16
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact17 : List Piece :=
  [⟨106/4,.p7_3,.direction⟩,
   ⟨136/4,.p7_3p8,.direction⟩,
   ⟨182/4,.p7_6p1,.direction⟩,
   ⟨293/4,.p9_6p75,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def relaxed17 : List Piece :=
  [⟨100/4,.p7_3,.direction⟩,
   ⟨125/4,.p7_3,.direction⟩,
   ⟨171/4,.p7_4p9,.direction⟩,
   ⟨261/4,.p9_6p75,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def strip17 : Strip where
  band := band17
  first := exact17
  second := relaxed17
  line := valid17
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact18 : List Piece :=
  [⟨109/4,.p7_3,.direction⟩,
   ⟨150/4,.p7_3p8,.direction⟩,
   ⟨248/4,.p7_6p1,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def relaxed18 : List Piece :=
  [⟨103/4,.p7_3,.direction⟩,
   ⟨135/4,.p7_3,.direction⟩,
   ⟨202/4,.p7_4p9,.direction⟩,
   ⟨429/4,.p9_10,.direction⟩,
   ⟨0,.p9_18,.direction⟩]

def strip18 : Strip where
  band := band18
  first := exact18
  second := relaxed18
  line := valid18
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

def exact19 : List Piece :=
  [⟨114/4,.p7_3,.direction⟩,
   ⟨170/4,.p7_3p8,.direction⟩,
   ⟨316/4,.p9_5,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def relaxed19 : List Piece :=
  [⟨107/4,.p7_3,.direction⟩,
   ⟨151/4,.p7_3p8,.direction⟩,
   ⟨283/4,.p7_6p1,.direction⟩,
   ⟨0,.p9_10,.direction⟩]

def strip19 : Strip where
  band := band19
  first := exact19
  second := relaxed19
  line := valid19
  intercept := by decide +kernel
  exact_check := by decide +kernel
  relaxed_check := by decide +kernel

end
end Leech24.SpectrumGrid
