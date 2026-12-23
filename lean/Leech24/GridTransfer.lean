import Leech24.GridQuadratic
import Leech24.PriceTable

/-!
# Transfer from a rational charge comparison to the actual spectral moments
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}
variable {b : OrthonormalBasis Ax ℝ Space}

def ceiling (a k : ℚ) (Y : Band) := min ((173/5)*(k+a)/312) ((k/7-Y.w)/Y.v)

def quick (P : Row) (Y : Band) (a k x y z : ℚ) : Bool :=
  let f := P.d + 7*P.e*(k-a)
  decide (0 ≤ P.e ∧ f < 0) && pass P.a (P.b + P.e*a*k + f*y) (P.c + f*x) (ceiling a k Y) z

theorem var_limit (hb : SectionBounds d a k) (hw : Y.w ≤ 0) (hv : Y.valid = true)
    (hg : (Y.v:ℝ) * varD d ^ 2 + Y.w * varD d ≤ thirdD d) :
    varD d ≤ (ceiling a k Y:ℝ) := by
  unfold ceiling
  push_cast
  rw [show (173:ℝ)/5 = 34.6 by norm_num]
  exact range_bound hb (by exact_mod_cast hw) (Y.positive hv) hg

theorem quick.bound (ht : quick P Y a k x y z = true)
    (hb : SectionBounds d a k) (hu : varD d ≤ (ceiling a k Y:ℝ))
    (hg : (x:ℝ) * varD d ^ 2 + y * varD d ≤ thirdD d) : P.real.value d < z := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨he,hf⟩,hr⟩ := ht
  have hh := pass.bound hr (var_nonneg d) hu
  push_cast at hh
  have hd := Rat.cast_lt (K := ℝ) |>.mpr hf
  push_cast at hd
  exact lt_of_le_of_lt (major_cost P.real hb (by unfold Row.real; dsimp; exact_mod_cast he)
    hd hg) hh

inductive Method where
  | variance | mass | direction

def Method.slope (Y : Band) (a : ℚ) : Method → ℚ × ℚ
  | .variance => (1,-1)
  | .mass => (312/(7*(173/5)),-2*a/7)
  | .direction => (Y.v,Y.w)

theorem slope_bound (t : Method) (ha : admitted b d) (hb : SectionBounds d a k)
    (hg : (Y.v:ℝ) * varD d ^ 2 + Y.w * varD d ≤ thirdD d) :
    ((t.slope Y a).1:ℝ) * varD d ^ 2 + (t.slope Y a).2 * varD d ≤ thirdD d := by
  cases t
  · simp only [Method.slope,Rat.cast_one,Rat.cast_neg]
    linarith only [skew_basic ha hb.zero]
  · simp only [Method.slope]; push_cast
    rw [show (173:ℝ)/5 = 34.6 by norm_num]
    exact hb.cubic
  exact hg

end
end Leech24.SpectrumGrid
