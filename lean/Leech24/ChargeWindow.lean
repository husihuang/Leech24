import Leech24.ChargeFormula

/-!
# Monotonicity in the excess second power, without differentiation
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
variable {m : Charge}

def floorD (m : Charge) (l u : ℝ) := m.B + 2*m.eta l*pairSq u

structure Window (m : Charge) (l u : ℝ) : Prop where
  lo : 23 ≤ l
  hi : l ≤ u
  b : 0 < m.b
  c : 0 < m.c
  d : m.d < 0
  e : 0 < m.e
  neg : m.eta u < 0
  growth : 2 < m.floorD l u
  convex : 1 < 4*m.floorD l u + 2*m.eta l*(4*u-69.2)^2

theorem pair_diff (x y : ℝ) :
    pairSq y - pairSq x = (y-x)*(2*y+2*x-69.2) := by unfold pairSq; ring

theorem pair_nn (x : ℝ) : 0 ≤ pairSq x := by unfold pairSq; positivity

theorem pair_incr (hl : 23 ≤ X) (hu : X ≤ Y) : pairSq X ≤ pairSq Y := by
  rw [← sub_nonneg,pair_diff]
  exact mul_nonneg (sub_nonneg.mpr hu) (by linarith)

theorem eta_diff (m : Charge) (x y : ℝ) :
    m.eta y - m.eta x = (y-x)*(m.e/34.6) := by unfold eta H; ring

namespace Window
variable (h : Window m l u)
include h

theorem monotone : Monotone m.eta := by
  intro x y he
  rw [← sub_nonneg,eta_diff]
  exact mul_nonneg (sub_nonneg.mpr he) (div_nonneg h.e.le (by norm_num))

theorem lt (hu : K ≤ u) : m.eta K < 0 := (h.monotone hu).trans_lt h.neg

theorem down (hu : K ≤ u) : m.H K ≤ 0 := by
  have he := h.lt hu
  unfold eta at he
  norm_num at he
  linarith [h.c]

theorem deriv (hl : l ≤ K) (hx : 0 ≤ X) (h1 : X ≤ pairSq u) (h2 : Y ≤ pairSq u)
    (hy : 0 ≤ Y) : m.floorD l u ≤ m.B + m.eta K*(X+Y) := by
  have ha := mul_le_mul_of_nonneg_right (h.monotone hl) (add_nonneg hx hy)
  have hb := mul_le_mul_of_nonpos_left (add_le_add h1 h2) (h.lt h.hi).le
  unfold floorD
  linarith only [ha,hb]

theorem rising (hl : l ≤ K) (hu : K ≤ u) (hx : 0 ≤ X) (hy : X ≤ pairSq K) :
    m.envelope K X ≤ m.endpoint K := by
  have hp := pair_incr (h.lo.trans hl) hu
  have he := h.deriv hl hx (hy.trans hp) hp (pair_nn K)
  have ha := mul_nonneg (sub_nonneg.mpr hy) ((show 0 ≤ m.floorD l u by
    linarith only [h.growth]).trans he)
  unfold endpoint envelope
  linarith only [ha]

theorem upper (hl : l ≤ K) (hu : K ≤ u) (hp : caps d)
    (hd : ∑ i, d i = 0) (hK : ∀ i, d i ≤ K) : m.value d ≤ m.endpoint K := by
  have h0 : 0 ≤ K := by linarith [h.lo]
  exact (m.c16 hp hd hK h0 h.d.le h.e.le (h.down hu)).trans
    ((m.lift_c16 h.b.le h.c.le d K).trans (h.rising hl hu (le_max_right _ _) (hp.excess_le hd hK)))
end Window
end Charge

end
end Leech24.Rigidity
