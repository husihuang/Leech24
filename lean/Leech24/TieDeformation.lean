import Leech24.TiedSubspace
import Leech24.RankOneFamily

/-!
# Stretching the orthogonal complement by the prescribed amount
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

def perpendicular (K : Submodule ℝ Space) := Kᗮ.starProjection

theorem perp_zero : perpendicular K x = 0 ↔ x ∈ K := by
  rw [perpendicular,K.starProjection_orthogonal_val,sub_eq_zero,eq_comm,
    Submodule.starProjection_eq_self_iff]

theorem split_q (K : Submodule ℝ Space) (x : Space) :
    q x = q (K.starProjection x) + q (perpendicular K x) :=
  Submodule.norm_sq_eq_add_norm_sq_starProjection x K

def stretchMap (K : Submodule ℝ Space) (η : ℝ) : Space →ₗ[ℝ] Space :=
  K.starProjection.toLinearMap + √(1+η/2) • (perpendicular K).toLinearMap

theorem stretchMap_q (hη : 0 ≤ η) (K : Submodule ℝ Space) (x : Space) :
    q (stretchMap K η x) = q x + η/2 * q (perpendicular K x) := by
  have he : ⟪perpendicular K x,K.starProjection x⟫ = 0 := by
    rw [perpendicular,K.starProjection_orthogonal_val]
    exact K.starProjection_inner_eq_zero x _ (K.starProjection_apply_mem _)
  change q (K.starProjection x + √(1+η/2) • perpendicular K x) = _
  rw [q_add,q_smul,real_inner_smul_right,real_inner_comm (perpendicular K x),he,
    Real.sq_sqrt (by positivity),split_q K x]
  ring

def Stretch (K : Submodule ℝ Space) (η : ℝ) (P : Space ≃L[ℝ] Space) :=
  ∀ x, q (P x) = q x + η/2 * q (perpendicular K x)

theorem exists_stretch (K : Submodule ℝ Space) (hη : 0 ≤ η) : ∃ P, Stretch K η P := by
  have hi : Function.Injective (stretchMap K η) := by
    intro x y he
    have hz := stretchMap_q hη K (x-y)
    rw [map_sub,he,sub_self,q_zero] at hz
    apply sub_eq_zero.mp
    apply q_eq_zero.mp
    exact le_antisymm (by linarith only [hz,mul_nonneg (by positivity : 0 ≤ η/2) (q_nonneg (perpendicular K (x-y)))]) (q_nonneg _)
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv,stretchMap_q hη K⟩

theorem Stretch.lower (hp : Stretch K η P) (hη : 0 ≤ η) (x : Space) : q x ≤ q (P x) := by
  rw [hp x]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ η/2) (q_nonneg _))

theorem Stretch.upper (hp : Stretch K η P) (hη : 0 ≤ η) (x : Space) :
    q (P x) ≤ (1+η/2)*q x := by
  have h : q (perpendicular K x) ≤ q x := by
    linarith only [split_q K x,q_nonneg (K.starProjection x)]
  rw [hp x,add_mul,one_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ η/2)) _

theorem Stretch.unchanged (hp : Stretch K η P) (hη : 0 < η) (x : Space) :
    q (P x) = q x ↔ x ∈ K := by
  rw [hp x,add_eq_left,mul_eq_zero,or_iff_right (by positivity : η/2 ≠ 0),q_eq_zero,perp_zero]

theorem Stretch.packing (hp : Stretch (U r) η P) (hη : 0 < η) :
    packingRadius (deform P) = 1 := by
  have hc := deform_carries P
  apply le_antisymm
  · have he := ((hp.unchanged hη _).mpr (fixed_mem r)).trans (fixed_q r)
    have hn : P (fixedRoot r) ≠ 0 := fun h => by rw [h,q_zero] at he;norm_num at he
    have hl := packing_le ((hc _).mp (fixed_lattice r)) hn
    unfold q at he
    nlinarith only [hl,he]
  apply packing_ge.mpr
  intro y hy hn
  obtain ⟨x,rfl⟩ := P.surjective y
  have hx := standard_min x ((hc x).mpr hy) (fun hz => hn (by rw [hz,map_zero]))
  have hh := hx.trans (hp.lower hη.le x)
  unfold q at hh
  nlinarith only [hh,norm_nonneg (P x)]

theorem Stretch.covering (hp : Stretch K η P) (hη : 0 ≤ η) :
    coveringRadius (deform P)^2 ≤ 2+η := by
  apply covering_sq_le.mpr
  intro y
  obtain ⟨x,rfl⟩ := P.surjective y
  obtain ⟨v,hv,ht⟩ := standard_covers x
  refine ⟨P v,(deform_carries P v).mp hv,?_⟩
  rw [← map_sub]
  exact (hp.upper hη _).trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))

end
end Leech24.Ties
