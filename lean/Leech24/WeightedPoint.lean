import Leech24.WindowFit

/-!
# The endpoint convention at eight and equation (31)
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

namespace WindowFit

open Angle Laguerre

theorem at_eight (h : WindowFit p A G c) (hg : p.gap = 0) :
    A.P 8*Real.exp (-(p₀*8)) + p.cost 8 + (c:ℝ)*radialW 8 ≤ gstar G 8 := by
  have hl := h.left 0 (by simp [hg]) (by norm_num)
  have hr := h.right 0 (by simp [hg]) (by norm_num)
  simp only [Band.Weighted,Band.edgeSide,axis,Bool.false_eq_true,if_false,if_true,
    sub_zero,add_zero] at hl hr
  rw [Plan.at_eight hg,radialW,radialWeight]
  norm_num [weight]
  linarith only [hl,hr]

theorem point (h : WindowFit p A G c) (hl : 4 ≤ x) (hu : x ≤ 48)
    (hg : x-8 ≤ -(p.gap:ℝ) ∨ p.gap ≤ x-8) :
    phi A.primal x + p.cost x + (c:ℝ)*radialW x ≤ gstar G x := by
  rw [h.pair.toValid.phi]
  have hp : 0 ≤ (p.gap:ℝ) := by exact_mod_cast h.valid.nonneg
  rcases lt_trichotomy x 8 with hx|hx|hx
  · have hd : (p.gap:ℝ) ≤ 8-x := by rcases hg with hh|hh <;> linarith
    have hw : weight x = 1 := by simp [weight,hx,show x ≠ 0 by linarith]
    have ha : axis true (8-x) = x := by simp [axis]
    have hs := h.left _ hd (by linarith)
    rw [Band.Weighted,← p.side_eq (by linarith) (by rw [ha]; linarith),Band.edgeSide,
      if_pos rfl,ha] at hs
    rw [radialW,radialWeight,hw,one_mul,← mul_assoc]
    exact hs
  · subst x
    have hh : (p.gap:ℝ) = 0 := by rcases hg with hh|hh <;> linarith
    exact h.at_eight (by exact_mod_cast hh)
  have hd : (p.gap:ℝ) ≤ x-8 := by rcases hg with hh|hh <;> linarith
  have ha : axis false (x-8) = x := by simp [axis]
  have hs := h.right _ hd (by linarith)
  rw [Band.Weighted,← p.side_eq (by linarith) (by rw [ha]; linarith),Band.edgeSide,
    if_neg (by decide),ha] at hs
  have hw : radialW x = 0 := by
    simp [radialW,radialWeight,weight,hx.ne',not_lt.mpr hx.le]
  rw [hw,mul_zero]
  exact hs

end WindowFit
end
end Leech24.Radial
