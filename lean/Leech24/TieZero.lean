import Leech24.TieDeformation
import Mathlib.Algebra.Order.Round

/-!
# The first parity class with no direction left at length squared eight
-/
namespace Leech24.Ties
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Packing Real
open scoped InnerProductSpace
variable {x y : Space} {i j : Ax} {r : ℕ} {η : ℝ} {K : Submodule ℝ Space}
  {P : Space ≃L[ℝ] Space}

open Stability

theorem class_iff (P : Space ≃L[ℝ] Space) : SameClass (deform P) (P x) (P y) ↔ SameClass Λ x y := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨w,rfl⟩ := P.surjective z
    exact ⟨w,(deform_carries P _).mpr hz,P.injective (by rw [map_sub,map_add,he])⟩
  rintro ⟨z,hz,he⟩
  exact ⟨P z,(deform_carries P _).mp hz,by rw [← map_sub,he,map_add]⟩

theorem parity_iff (P : Space ≃L[ℝ] Space) :
    P x ∈ paritySet (deform P) (P y) ↔ x ∈ paritySet Λ y :=
  and_congr (deform_carries P x).symm (class_iff P)

theorem identity (x : Space) :
    q x = ⟪fixedRoot 0,x⟫^2/4 + q (perpendicular (U 0) x) := by
  have hh := split_q (U 0) x
  have he : q ((U 0).starProjection x) = ⟪fixedRoot 0,x⟫^2/4 := by
    rw [U_zero,Submodule.starProjection_singleton,q_smul,fixed_q,
      show ‖fixedRoot 0‖^2 = 4 from fixed_q 0]
    norm_num
    ring
  rwa [he] at hh

theorem projected (hx : SameClass Λ (v 0) x) :
    4 ≤ q (perpendicular (U 0) x) := by
  let z := round (⟪fixedRoot 0,x⟫/8)
  let y := (z:ℝ) • fixedRoot 0
  have hy : y ∈ Λ := by
    rw [show y = z • fixedRoot 0 from Int.cast_smul_eq_zsmul ℝ _ _]
    exact Λ.smul_mem _ (fixed_lattice 0)
  have hp : perpendicular (U 0) y = 0 := perp_zero.mpr ((U 0).smul_mem _ (fixed_mem 0))
  have hh : SameClass Λ x (x-(y+y)) := ⟨y,hy,by rw [sub_sub_cancel]⟩
  have hl := lower (hx.trans hh)
  rw [identity,map_sub,map_add,hp,add_zero,sub_zero,inner_sub_right,inner_add_right,
    show ⟪fixedRoot 0,y⟫ = (z:ℝ)*4 by
      rw [show y = (z:ℝ) • fixedRoot 0 from rfl,real_inner_smul_right,
        real_inner_self_eq_norm_sq,show ‖fixedRoot 0‖^2 = 4 from fixed_q 0]] at hl
  have hz : |⟪fixedRoot 0,x⟫/8-(z:ℝ)| ≤ 1/2 := abs_sub_round _
  have hs := sq_le_sq.mpr (hz.trans (le_abs_self _))
  linarith only [hl,hs]

theorem projected_axis : q (perpendicular (U 0) (v 0)) = 4 := by
  have ht := identity (v 0)
  have hh : ⟪fixedRoot 0,v 0⟫ = 4 := by
    change ⟪axisHole 0-axisHole 1,axisHole 0+axisHole 0⟫ = _
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      axis_cross (by decide : (1:Ax) ≠ 0),show ‖axisHole 0‖^2 = 2 from axis_q 0]
    norm_num
  rw [hh,v_q] at ht
  linarith

theorem Stretch.class_minimum (hp : Stretch (U r) η P) (hη : 0 < η) :
    IsLeast (q '' paritySet (deform P) (P (v 0))) (if r = 0 then 8+2*η else 8) := by
  have hx : P (v 0) ∈ paritySet (deform P) (P (v 0)) :=
    (parity_iff P).mpr ⟨v_mem _,SameClass.refl _⟩
  constructor
  · refine ⟨_,hx,?_⟩
    split
    next h =>
      subst r
      rw [hp _,v_q,projected_axis];ring
    next h => exact ((hp.unchanged hη _).mpr (preserved.mpr (by simp;omega))).trans (v_q 0)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,rfl⟩ := P.surjective y
  have hx' := ((parity_iff P).mp hy).2
  split
  next h =>
    subst r
    rw [hp x]
    linarith only [Ties.lower hx',mul_le_mul_of_nonneg_left (projected hx') hη.le]
  exact (Ties.lower hx').trans (hp.lower hη.le _)

end
end Leech24.Ties
