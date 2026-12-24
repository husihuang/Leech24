import Leech24.FrameMonotone
import Leech24.VertexColumns

/-!
# The manuscript proof excluding the additional line via (13) and (14)
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset
variable {s r X Y Z Z' z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

theorem endpoint14 (hX : X = 24 - 2*Y) (hy : 0 ≤ Y)
    (hz : 0 ≤ z) (hu : z ≤ 21/100)
    (hZ : z^2/(1+2*z) + (Y-z/(1+2*z))/20 - 23/1600 ≤ Z) :
    remainder14 X Y Z z (1/100) < 0 := by
  have hh : 2*(1/100)*coefficient X z = shift X z := by
    unfold coefficient shift
    ring
  have hf : firstPart X Y z (1/100) ≤ G Y (loss z) := by
    rw [complete14 X Y Z z (by norm_num),hh]
    exact energy_upper hX hy hz hu
  have hp : P Y (loss z) ≤ argument X Y Z z (1/100) := by
    rw [argument,hh]
    exact penalty_lower hX hz hu hZ
  obtain ⟨hl,hr⟩ := loss_bounds hz hu
  have hm := pow_le_pow_left₀ (le_max_right (P Y (loss z)) 0) (max_le_max hp le_rfl) 2
  exact sub_neg.mpr ((hf.trans_lt (strict_test hy hl hr)).trans_le hm)

theorem Columns.frame_equation14 (a : Columns f t s)
    (hp : q p ≤ s) (he : ∀ i, 2*⟪p,f i⟫ = t i+s) (m : Ax)
    {v : ℝ} (hv : 0 ≤ v) (hvz : v ≤ t m)
    (hn : q u = 1+v) (hu : ∀ i, 2*|⟪u,f i⟫| ≤ v+t i)
    (hZ : Z' ≤ Z₀ t) :
    0 ≤ remainder14 (X₀ t) (Y₀ t) Z' (t m) s := by
  have hne : p ≠ 0 := by
    intro h
    have hx := he 1
    rw [h,inner_zero_left] at hx
    linarith only [hx,a.pos,a.lower 1 (by decide)]
  apply equation14 a.pos a.X_nonneg (hv.trans hvz) hZ
  exact fun _ hr => (extra_lower a hv hp hne he u hr).trans (extra_upper a hv hvz hn hu)

theorem Columns.endpoint_exclusion (a : Columns f t s)
    (hp : q p ≤ s) (he : ∀ i, 2*⟪p,f i⟫ = t i+s) (m : Ax)
    {v : ℝ} (hv : 0 ≤ v) (hvz : v ≤ t m)
    (hn : q u = 1+v) (hu : ∀ i, 2*|⟪u,f i⟫| ≤ v+t i) : False := by
  obtain ⟨hy,hy'⟩ := a.Y_small hp he
  have hh := a.frame_equation14 hp he m hv hvz hn hu (le_refl _)
  have hm := monotone14 a.X_nonneg hy'.le (hv.trans hvz) a.pos a.small (Z₀ t)
  exact (endpoint14 a.X_eq hy.le (hv.trans hvz) (a.upper m) (a.Z_lower m)).not_ge
    (hh.trans hm)

end
end Leech24.Extraction
