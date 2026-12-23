import Leech24.MovingCenter
import Leech24.IntrusionIndex

/-!
# The exact minimum under a single-axis perturbation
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

open Frame.Shell Packing

theorem unchanged_minimum (hp : PackingMap P)
    (he : ∃ v ∈ Standard.Λ, q (P v) = 4) :
    packingRadius (Stability.deform P) = 1 := by
  have hc := Stability.deform_carries P
  apply le_antisymm
  · obtain ⟨x,hx,hq⟩ := he
    have hn : P x ≠ 0 := fun h => by rw [h,q_zero] at hq; norm_num at hq
    have hl := packing_le ((hc x).mp hx) hn
    unfold q at hq
    nlinarith only [hl,hq]
  apply packing_ge.mpr
  intro y hy hn
  obtain ⟨x,rfl⟩ := P.surjective y
  have hh := hp x ((hc x).mpr hy) (fun hz => hn (by rw [hz,map_zero]))
  unfold q at hh
  nlinarith only [hh,norm_nonneg (P x)]

theorem short_bound (hx : H.center+x ∈ Standard.Λ) (hl : q x = lengthSq s)
    (hz : z ∈ Standard.Λ) (hq : q z = 4) :
    |⟪x,z⟫| ≤ 2+mass s := by
  have hp := distance_lower (H := H) (y := x+z)
    (by rw [← add_assoc]; exact Standard.Λ.add_mem hx hz)
  have hm := distance_lower (H := H) (y := x-z)
    (by rw [← add_sub_assoc]; exact Standard.Λ.sub_mem hx hz)
  rw [q_add,hl,lengthSq,hq] at hp
  rw [q_sub,hl,lengthSq,hq] at hm
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩

theorem Small.equality (h : Small s) :
    (1+delta s)*4 - lossQ s*(2+mass s)^2 = 4 := by
  unfold lossQ mass
  have := h.gap; field_simp; ring

namespace OneAxis
variable (h : OneAxis P x s)
include h

theorem packs (hx : H.center+x ∈ Standard.Λ) : PackingMap P := by
  intro z hz hn
  by_cases hq : z ∈ shell4
  · have he := (mem_sphere.mp hq).2
    have hh := short_bound hx h.length hz he
    have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hu
    rw [h.eval,he]
    linarith only [mul_le_mul_of_nonneg_left hu h.small.loss_bounds.1.le,h.small.equality]
  have hh := Stability.shell_gap hz hn hq
  have ht := mul_le_mul h.small.axial_low hh (by norm_num : (0:ℝ) ≤ 6) h.small.axial_pos.le
  exact le_trans (by linarith only [ht]) (h.lower z)

theorem attained (hx : Level H x k) (hu : k < n) :
    ∃ v ∈ Standard.Λ, q (P v) = 4 := by
  obtain ⟨i,hi⟩ := empty_index hx hu 0
  have he := h.length.symm.trans hx.2
  rw [lengthSq,sqRadius,mul_div_assoc] at he
  have ht : ⟪x,H.y 0 i⟫ = mass s := by linarith only [hi,he]
  have hq : q (x-H.y 0 i) = 4 := by
    rw [q_sub,H.radius,ht,h.length,lengthSq]; ring
  have hs : ⟪x,x-H.y 0 i⟫ = 2 + mass s := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,← q,h.length,lengthSq,ht]; ring
  refine ⟨x-H.y 0 i,diff_mem hx.1.1 (H.site 0 i),?_⟩
  rw [h.eval,hq,hs,h.small.equality]

theorem packing (hx : Level H x k) (hu : k < n) :
    packingRadius (Stability.deform P) = 1 :=
  unchanged_minimum (h.packs hx.1.1) (h.attained hx hu)

theorem eq_F17 (hx : H.center+x ∈ Standard.Λ) :
    distanceSq P (shift P x s) x < 2 ∧
    ∀ y, H.center+y ∈ Standard.Λ → y ≠ x →
      2+4*s^4 ≤ distanceSq P (shift P x s) y - q (shift P x s) :=
  ⟨h.enters,fun _ hy hn => h.others (distance_lower hy) (diff_min hx hy hn)⟩

end OneAxis

end
end Leech24.Intrusion
