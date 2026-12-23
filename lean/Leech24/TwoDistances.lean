import Leech24.TwoAxis
import Leech24.IntrusionPacking

/-!
# Exact packing and the three distance estimates for the density-constrained examples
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

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}
variable {D : Directions H x}

def shifted (P : Space ≃L[ℝ] Space) (D : Directions H x) (B : ℝ) :=
  (B/1.001) • P D.v

namespace TwoAxis

variable (h : TwoAxis P D B)
include h
omit [NeZero n] [NeZero r]

theorem packs : PackingMap P := by
  intro y hy hn
  by_cases he : y ∈ shell4
  · have hq := (Frame.Shell.mem_sphere.mp he).2
    have ht := pow_le_pow_left₀ (abs_nonneg _) (D.root_bound hy hq) 2
    rw [sq_abs] at ht
    rw [h.eval,hq]
    linarith only [ht,mul_nonneg h.pos.le (sq_nonneg ⟪D.w,y⟫)]
  linarith only [Stability.shell_gap hy hn he,h.lower y]

theorem packing : Packing.packingRadius (Stability.deform P) = 1 := by
  apply unchanged_minimum h.packs
  refine ⟨D.f,D.fm,?_⟩
  rw [h.eval,D.qf,D.zf,D.wf]
  ring

theorem paired (y : Space) :
    ⟪P y,shifted P D B⟫ = B*⟪D.v,y⟫ := by
  rw [shifted,real_inner_smul_right,h.pair,real_inner_comm D.v D.z,D.vz,
    real_inner_comm D.v D.w,D.vw,real_inner_comm D.v y]
  ring

theorem center_cost : q (shifted P D B) = 82*B^2/1.001 := by
  rw [shifted,q_smul,h.eval,D.qv,real_inner_comm D.v D.z,D.vz,
    real_inner_comm D.v D.w,D.vw]
  ring

theorem nearest (a : Fin r) (i : Fin n) :
    2.001 ≤ distanceSq P (shifted P D B) (H.y a i) - q (shifted P D B) := by
  have hz := pow_le_pow_left₀ (abs_nonneg _) (D.zn a i) 2
  rw [sq_abs] at hz
  rw [distanceSq,q_sub,h.paired,h.eval,H.radius]
  linarith only [hz,mul_le_mul_of_nonneg_left (D.wn a i) h.pos.le]

theorem first (hy : Level H y 1) :
    0.999*(2+2/n) - 56*B/n + 82*B^2/1.001 ≤ distanceSq P (shifted P D B) y := by
  have ht := h.lower y
  rw [hy.2,sqRadius,Nat.cast_one,mul_one] at ht
  have hl := mul_le_mul_of_nonneg_left (D.vf y hy) h.pos.le
  rw [distanceSq,q_sub,h.paired,h.center_cost]
  simp only [div_eq_mul_inv] at ht hl ⊢
  linarith only [ht,hl]

theorem second (hx : Level H x 2) :
    distanceSq P (shifted P D B) x ≤ 1.001*(2+4/n) - 112*B/n + 82*B^2/1.001 := by
  rw [distanceSq,q_sub,h.paired,h.center_cost,h.eval,hx.2,D.vx,D.wx,sqRadius]
  push_cast
  simp only [div_eq_mul_inv]
  linarith only [sq_nonneg ⟪D.z,x⟫]

end TwoAxis

end
end Leech24.Intrusion
