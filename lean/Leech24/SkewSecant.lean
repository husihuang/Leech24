import Leech24.BasicSkew

/-!
# A secant test for the polynomial coefficients of the skewness bound
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

namespace Skew
variable {a e b f c v w l r : ℝ}

def mid (a e b f c w u : ℝ) :=
  312 * ((b+f*u) - 2*(24/23)*u^2*(a+e*u) - (3/23)*u*c) + 2184*c*w

theorem secant (hl : 0 ≤ l) (hu : l ≤ u) (hr : u ≤ r)
    (ha : a+e*l ≤ 0) (he : e ≤ 0)
    (h₁ : mid a e b f c w l ≤ 0) (h₂ : mid a e b f c w r ≤ 0) :
    mid a e b f c w u ≤ 0 := by
  rcases (hu.trans hr).eq_or_lt with h|h
  · rw [le_antisymm (hr.trans_eq h.symm) hu]; exact h₁
  have hv : 0 ≤ -(a+e*(l+u+r)) := by
    linarith only [ha,mul_nonpos_of_nonpos_of_nonneg he (show 0 ≤ u+r from
      add_nonneg (hl.trans hu) (hl.trans (hu.trans hr)))]
  have hh := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr hr)) (sub_nonneg.mpr h.le)) hv
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr h)
  have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) h₁
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h₂
  unfold mid at *
  linarith only [hs,ht,hh]

def Conditions (a e b f c l r v w : ℝ) : Prop :=
  0 < c ∧ e ≤ 0 ∧ f ≤ 0 ∧ a+e*l ≤ 0 ∧
  312^2 * (a+e*l) + 2184*c*v ≤ 0 ∧
  mid a e b f c w l ≤ 0 ∧ mid a e b f c w r ≤ 0 ∧
  -(24/23)*(b+f*r) + (600/529)*r*c ≤ 0

set_option maxHeartbeats 600000 in
theorem eliminate (hh : Conditions a e b f c l r v w)
    (hl : 0 ≤ l) (hu : l ≤ u) (hr : u ≤ r) (hV : 0 ≤ V)
    (ht : let M := 312*V - (24/23)*u^2
          0 ≤ M^2 * (a+e*u) + M * (b+f*u) +
            (2184*G - (3/23)*312*u*V + (600/529)*u^3) * c) :
    v*V^2 + w*V ≤ G := by
  obtain ⟨hc,he,hf,ha,h₂,h₁,h₁',h₀⟩ := hh
  have hh := secant hl hu hr ha he h₁ h₁'
  have hi := mul_le_mul_of_nonpos_left hu he
  have h2 : 312^2 * (a+e*u) + 2184*c*v ≤ 0 := by linarith only [hi,h₂]
  have h0 : (24/23)^2 * u^2 * (a+e*u) - (24/23)*(b+f*u) + (600/529)*u*c ≤ 0 := by
    have hj : a+e*u ≤ 0 := by linarith only [ha,hi]
    have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hj
    linarith only [h₀,mul_le_mul_of_nonpos_left hr hf,mul_le_mul_of_nonneg_right hr hc.le,hm]
  have hb := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg V)
  have hd := mul_nonpos_of_nonpos_of_nonneg hh hV
  have hz := mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg u)
  apply le_of_mul_le_mul_left _ hc
  dsimp only at ht
  unfold mid at hd
  linarith only [ht,hb,hd,hz]

end Skew

end
end Leech24.Rigidity
