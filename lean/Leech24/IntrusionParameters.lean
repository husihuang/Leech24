import Leech24.RankOneFamily
import Leech24.ExteriorInequality

/-!
# The parameters of the one-axis deformation in (F16)
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

def mass (s : ℝ) := 2*s/(1-s)
def lengthSq (s : ℝ) := 2+2*mass s
def delta (s : ℝ) := 2*s^2
def lossQ (s : ℝ) := delta s*(1-s)^2
def tilt (s : ℝ) := s*(1-s)*(1-3*s^2)
def axial (s : ℝ) := 1-2*s^2+4*s^4
def total (s : ℝ) := delta s*(22+2*s^2)
def targetSq (s : ℝ) := lengthSq s*(axial s-tilt s)^2/axial s
def margin (s : ℝ) := 2+4*s^4

structure Small (s : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ 1/8

namespace Small

theorem gap (h : Small s) : 0 < 1-s := by linarith only [h.le]

theorem mass_range (h : Small s) : 0 < mass s ∧ mass s ≤ 2/7 := by
  rw [mass,div_le_iff₀ h.gap]
  exact ⟨div_pos (mul_pos (by norm_num) h.pos) h.gap,
    by linarith only [h.le]⟩

theorem sq_range (h : Small s) : 2 < lengthSq s ∧ lengthSq s ≤ 18/7 := by
  unfold lengthSq
  constructor <;> linarith only [h.mass_range.1,h.mass_range.2]

theorem length_id (h : Small s) : lengthSq s * (1-s) = 2*(1+s) := by
  rw [lengthSq,mass]
  have := h.gap; field_simp; ring

theorem relation (h : Small s) :
    1+delta s - lossQ s*lengthSq s = axial s := by
  have hh := congrArg (fun y => delta s*(1-s)*y) h.length_id
  unfold axial lossQ delta
  unfold delta at hh
  dsimp only at hh
  linarith only [hh]

theorem axial_low (h : Small s) : 31/32 ≤ axial s := by
  unfold axial
  linarith only [pow_le_pow_left₀ h.pos.le h.le 2,pow_nonneg h.pos.le 4]

theorem axial_pos (h : Small s) : 0 < axial s := by linarith only [h.axial_low]

theorem trace_bounds (h : Small s) :
    0 < total s ∧ total s ≤ 705/1024 ∧ total s < 0.735 := by
  have hp := h.pos
  have hh : total s ≤ 705/1024 := by
    unfold total delta
    linarith only [pow_le_pow_left₀ hp.le h.le 2,pow_le_pow_left₀ hp.le h.le 4]
  exact ⟨by unfold total delta; positivity,hh,by linarith only [hh]⟩

theorem loss_bounds (h : Small s) : 0 < lossQ s ∧ lossQ s ≤ 1/32 := by
  have hp := h.pos
  have hg := h.gap
  unfold lossQ delta
  refine ⟨by positivity,?_⟩
  have hh : (1-s)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hg.le (show 1-s ≤ 1 by linarith only [hp]) 2
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg s),pow_le_pow_left₀ hp.le h.le 2]

theorem tilt_bounds (h : Small s) : 4*lossQ s < tilt s ∧ tilt s ≤ 1/8 := by
  have hp := h.pos
  have hg := h.gap
  unfold tilt lossQ delta
  constructor
  · have hh : 0 < 1 - 8*s + 5*s^2 := by linarith only [h.le,pow_pos hp 2]
    linarith only [mul_pos (mul_pos hp hg) hh]
  have hh := mul_nonneg (mul_pos hp hg).le (sq_nonneg s)
  linarith only [hh,sq_nonneg s,h.le]

theorem tilt_pos (h : Small s) : 0 < tilt s := by
  linarith only [h.loss_bounds.1,h.tilt_bounds.1]

theorem excess (h : Small s) : 2 < margin s ∧ margin s < 2.01 := by
  unfold margin
  constructor <;> linarith only [pow_pos h.pos 4,pow_le_pow_left₀ h.pos.le h.le 4]

end Small

end
end Leech24.Intrusion
