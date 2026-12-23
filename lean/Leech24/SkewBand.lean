import Leech24.SkewSecant
import Leech24.SkewIntegral
import Leech24.BottomSpectrum

/-!
# Rational endpoint certificates for the skewness bound (C11)
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

namespace Skew

def midQ (a e b f c w u : ℚ) :=
  312 * ((b+f*u) - 2*(24/23)*u^2*(a+e*u) - (3/23)*u*c) + 2184*c*w

def check (a e b f c l r v w : ℚ) : Bool :=
  decide (0 < c ∧ e ≤ 0 ∧ f ≤ 0 ∧ a+e*l ≤ 0 ∧
    312^2 * (a+e*l) + 2184*c*v ≤ 0 ∧
    midQ a e b f c w l ≤ 0 ∧ midQ a e b f c w r ≤ 0 ∧
    -(24/23)*(b+f*r) + (600/529)*r*c ≤ 0)

theorem checked {a e b f c l r v w : ℚ} (hh : check a e b f c l r v w = true) :
    Conditions a e b f c l r v w := by
  rw [check,decide_eq_true_eq] at hh
  unfold midQ at hh
  unfold Conditions mid
  simp only [← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at hh
  push_cast at hh
  exact hh

end Skew

structure Band where
  l : ℚ
  r : ℚ
  v : ℚ
  w : ℚ
  test : DirectionTest

namespace Band
variable (B : Band)

def basic :=
  decide (B.v = 1 ∧ B.w = -1)

def valid : Bool :=
  decide (0 < B.v) && (B.basic ||
    (decide (0 < B.l) && Skew.check B.test.a₀ B.test.a₁ B.test.b₀ B.test.b₁ B.test.c₀
      (1+B.l) (1+B.r) B.v B.w))

def holds (h : ℝ) := (B.l:ℝ) ≤ h ∧ h ≤ B.r

theorem positive (hv : B.valid = true) : 0 < (B.v:ℝ) := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact_mod_cast hv.1

theorem eq_C11 (hv : B.valid = true) (hb : Bottom d h) (hh : B.holds h)
    (ha : admitted b d) (hd : ∑ i, d i = 0) :
    (B.v:ℝ) * varD d ^ 2 + B.w * varD d ≤ thirdD d := by
  rw [valid,Bool.and_eq_true,Bool.or_eq_true] at hv
  rcases hv.2 with he|he
  · rw [basic,decide_eq_true_eq] at he
    rw [he.1,he.2]; push_cast
    linarith only [skew_basic ha hd]
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  have hp : 0 < (B.l:ℝ) := by exact_mod_cast he.1
  obtain ⟨i,hi⟩ := hb.attained (hp.trans_le hh.1)
  have hv := Skew.checked he.2
  push_cast at hv
  exact Skew.eliminate hv (by linarith only [hp]) (add_le_add_left hh.1 1)
    (add_le_add_left hh.2 1) (var_nonneg d) (B.test.inequality ha hd hi)

end Band

end
end Leech24.Rigidity
