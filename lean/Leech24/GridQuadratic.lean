import Leech24.ShapeStretch
import Leech24.SectionBounds
import Leech24.SkewBand

/-!
# Endpoint and vertex criteria for a quadratic on a closed interval
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {a D v w : ℝ}

def pass (a B C U D : ℚ) : Bool :=
  decide (a < D ∧ a + U*(B+U*C) < D ∧
    (0 ≤ C ∨ B ≤ 0 ∨ 0 ≤ B+2*U*C ∨ B^2 < -4*C*(D-a)))

theorem quadratic (hv : 0 ≤ V) (hu : V ≤ U)
    (ht : a < D ∧ a + U*(B+U*C) < D ∧
      (0 ≤ C ∨ B ≤ 0 ∨ 0 ≤ B+2*U*C ∨ B^2 < -4*C*(D-a))) :
    a + V*(B+V*C) < D := by
  obtain ⟨h₀,h₁,h₂⟩ := ht
  rcases le_or_gt (B+V*C) 0 with hl|hl
  · exact lt_of_le_of_lt (by linarith only [mul_nonpos_of_nonneg_of_nonpos hv hl]) h₀
  rcases le_or_gt 0 (B+(U+V)*C) with hr|hr
  · exact lt_of_le_of_lt (by linarith only [mul_nonneg (sub_nonneg.mpr hu) hr]) h₁
  have hc : C < 0 := by
    by_contra! h
    linarith only [hl,hr,mul_nonneg (hv.trans hu) h]
  rcases h₂ with h|h|h|h
  · exact (hc.not_ge h).elim
  · linarith only [h,hl,mul_nonpos_of_nonneg_of_nonpos hv hc.le]
  · linarith only [h,hr,mul_le_mul_of_nonpos_right hu hc.le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ -4*C by linarith only [hc])
  linarith only [h,sq_nonneg (B+2*C*V)]

theorem pass.bound {a B C U D : ℚ} (ht : pass a B C U D = true)
    (hv : 0 ≤ V) (hu : V ≤ U) :
    (a:ℝ) + V*((B:ℝ)+V*C) < D := by
  rw [pass,decide_eq_true_eq] at ht
  simp only [← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at ht
  push_cast at ht
  exact quadratic hv hu ht

theorem range_bound (hb : SectionBounds d A K)
    (hw : w ≤ 0) (hv : 0 < v) (hg : v * varD d ^ 2 + w * varD d ≤ thirdD d) :
    varD d ≤ min (34.6*(K+A)/312) ((K/7-w)/v) := by
  refine le_min hb.second ((le_div_iff₀ hv).mpr ?_)
  rcases (var_nonneg d).eq_or_lt with h|h
  · have he : varD d = 0 := h.symm
    rw [he,zero_mul]
    linarith only [hb.right,hw]
  apply le_of_mul_le_mul_left _ h
  linarith only [hg,hb.upper]

theorem major_cost (m : Charge) (hb : SectionBounds d A K)
    (he : 0 ≤ m.e) (hf : m.d+7*m.e*(K-A) < 0)
    (hg : v * varD d ^ 2 + w * varD d ≤ thirdD d) :
    m.value d ≤ m.a + varD d *
      ((m.b + m.e*A*K + (m.d+7*m.e*(K-A))*w) +
        varD d * (m.c + (m.d+7*m.e*(K-A))*v)) := by
  have h₁ := mul_le_mul_of_nonneg_left hb.fourth he
  have h₂ := mul_le_mul_of_nonpos_left hg hf.le
  unfold fourthD thirdD at h₁
  unfold thirdD at h₂
  unfold Charge.value
  linarith only [h₁,h₂]

end
end Leech24.SpectrumGrid
