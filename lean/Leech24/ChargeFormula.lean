import Leech24.CubicFloor

/-!
# The expected charge as a function of the spectral powers
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

variable {l u c X Y p r₀ : ℝ}

variable {J L₀ : ℝ}

structure Charge where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Charge
variable (m : Charge)

def value (d : Ax → ℝ) := m.a + m.b * varD d + m.c * varD d ^ 2 +
  (m.d/7*specPow d 3 + m.e*specPow d 4)/312

def H (K : ℝ) := m.d/7 + m.e*K

def C16 (d : Ax → ℝ) (K : ℝ) :=
  m.a + m.b * varD d + m.c * varD d ^ 2 +
  (m.H K*(excessSq d)^2/34.6 - 221*m.d/7 + 654*m.e)/312

def eta (K : ℝ) := m.c/312 + m.H K/34.6
def B := m.b + 164*m.c/312
def fixed := 312*m.a + 82*m.b + 82^2*m.c/312 - 221*m.d/7 + 654*m.e

def envelope (K x : ℝ) := (m.fixed + m.B*x + m.eta K*x^2)/312
def endpoint (K : ℝ) := m.envelope K (pairSq K)

theorem positive_side (h : caps d) (hd : ∑ i, d i = 0) (hu : ∀ i, d i ≤ K)
    (hl : 0 ≤ K) (he : 0 ≤ m.e) (hh : m.H K ≤ 0) :
    m.d/7 * posPower d 3 + m.e * posPower d 4 ≤ m.H K*(excessSq d)^2/34.6 := by
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonpos_left (h.cube hd) hh)
  unfold H
  linarith only [mul_le_mul_of_nonneg_left (quartic_upper hl hu) he]

theorem c16 (h : caps d) (hd : ∑ i, d i = 0) (hu : ∀ i, d i ≤ K)
    (hl : 0 ≤ K) (hd' : m.d ≤ 0) (he : 0 ≤ m.e) (hh : m.H K ≤ 0) :
    m.value d ≤ m.C16 d K := by
  obtain ⟨_,hc,hq⟩ := h.negative_bounds hd
  have h3 := spec_split d 3 (by decide)
  have h4 := spec_split d 4 (by decide)
  norm_num at h3 h4
  rw [value,C16,h3,h4]
  linarith only [m.positive_side h hd hu hl he hh,
    mul_le_mul_of_nonpos_left hc hd',mul_le_mul_of_nonneg_left hq he]

theorem expand (K x : ℝ) :
    m.envelope K x =
      m.a + m.b*((x+82)/312) + m.c*((x+82)/312)^2 +
      (m.H K*x^2/34.6 - 221*m.d/7 + 654*m.e)/312 := by
  unfold envelope fixed eta B; ring

theorem lift_c16 (hb : 0 ≤ m.b) (hc : 0 ≤ m.c) (d : Ax → ℝ) (K : ℝ) :
    m.C16 d K ≤ m.envelope K (excessSq d) := by
  have hh : varD d ≤ (excessSq d+82)/312 := by
    unfold varD excessSq
    linarith only [le_max_left (specPow d 2 - 82) 0]
  rw [C16,m.expand]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hb))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (var_nonneg d) hh 2) hc)) le_rfl

end Charge

end
end Leech24.Rigidity
