import Leech24.ChargeWindow

/-!
# The secant comparison in Table C5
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

namespace Charge

def chord (m : Charge) (l x : ℝ) :=
  ((2*x+2*l-69.2) * (m.B + m.eta l*(pairSq x+pairSq l)) +
   (m.e/34.6)*(pairSq x)^2)/312

theorem chord_id (m : Charge) (l x : ℝ) :
    m.endpoint x - m.endpoint l = (x-l)*m.chord l x := by
  rw [endpoint,endpoint,envelope,envelope,chord]
  rw [show m.eta x = (x-l)*(m.e/34.6) + m.eta l by linarith only [m.eta_diff l x]]
  conv => rhs; rw [← mul_div_assoc]
  rw [show (x-l) * ((2*x+2*l-69.2) * (m.B + m.eta l * (pairSq x + pairSq l)) +
      m.e/34.6 * pairSq x ^ 2) / 312 =
      ((pairSq x-pairSq l)*(m.B + m.eta l*(pairSq x+pairSq l)) +
        (x-l)*(m.e/34.6)*pairSq x^2)/312 by rw [pair_diff]; ring]
  ring

variable {m : Charge}
namespace Window
variable (h : Window m l u)
include h

theorem turn (hl : l ≤ K) (hu : K ≤ u) :
    0 ≤ 2*(m.B + m.eta l*(pairSq u+pairSq l)) +
      m.eta l*(2*K+2*l-69.2)*(2*u+2*K-69.2) := by
  have hd := h.deriv (K := l) le_rfl (pair_nn u) le_rfl
    (pair_incr h.lo h.hi) (pair_nn l)
  have hh : (2*K+2*l-69.2)*(2*u+2*K-69.2) ≤ (4*u-69.2)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith [h.lo]) (by linarith [h.lo])
  linarith only [hd,h.convex,mul_le_mul_of_nonpos_left hh (h.lt h.hi).le]

theorem chord_le (hl : l ≤ K) (hu : K ≤ u) : m.chord l K ≤ m.chord l u := by
  have hp := pair_incr (h.lo.trans hl) hu
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pair_nn K) hp 2)
    (div_nonneg h.e.le (by norm_num : (0:ℝ) ≤ 34.6))
  have hg := mul_nonneg (sub_nonneg.mpr hu) (h.turn hl hu)
  unfold chord
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine add_le_add ?_ hh
  have hd := congrArg (fun a => m.eta l*(2*K+2*l-69.2)*a) (pair_diff K u)
  dsimp only at hd
  linarith only [hg,hd]

theorem interpolate (hl : l ≤ K) (hu : K ≤ u) (he : K-l = p*(u-l)) :
    m.endpoint K ≤ (1-p)*m.endpoint l + p*m.endpoint u := by
  have hh := mul_le_mul_of_nonneg_left (h.chord_le hl hu) (sub_nonneg.mpr hl)
  rw [← chord_id,he,mul_assoc,← chord_id] at hh
  linarith only [hh]
end Window
end Charge

end
end Leech24.Rigidity
