import Leech24.GlobalStability
import Leech24.PositiveForm

/-!
# A rank-one family preserving the shortest distance
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}


open Frame.Shell Extraction Rigidity

open ExteriorBounds
variable {t : ℝ}

def deform (P : Space ≃L[ℝ] Space) :=
  ZLattice.comap ℝ Standard.Λ P.symm.toLinearMap

instance (P : Space ≃L[ℝ] Space) : DiscreteTopology (deform P) := by
  unfold deform; infer_instance

instance (P : Space ≃L[ℝ] Space) : IsZLattice ℝ (deform P) := by
  unfold deform; infer_instance

theorem deform_carries (P : Space ≃L[ℝ] Space) : Carries P (deform P) := by
  intro x
  change x ∈ Standard.Λ ↔ P.symm (P x) ∈ Standard.Λ
  rw [P.symm_apply_apply]

def stretch (t : ℝ) : Tensor := t • momentVec (basisVec 2)

theorem stretch_norm (ht : 0 ≤ t) : ‖stretch t‖ = t := by
  have hh := tensor_sq (basisVec 2) (basisVec 2)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,show ‖basisVec 2‖^2 = 1 from basis_norm 2] at hh
  have hn : ‖momentVec (basisVec 2)‖ = 1 := by
    nlinarith only [hh,norm_nonneg (momentVec (basisVec 2))]
  rw [stretch,norm_smul,Real.norm_of_nonneg ht,hn,mul_one]

theorem stretch_map (ht : 0 ≤ t) (hu : t < 1) :
    ∃ P : Space ≃L[ℝ] Space, err P.toLinearMap = stretch t :=
  realize_error ((sym_point (basisVec 2)).mul t) (by rw [stretch_norm ht]; exact hu)

theorem stretch_q (he : err P.toLinearMap = stretch t) (x : Space) :
    q (P x) = q x + t*(x 2)^2 := by
  have hh := moment_error P.toLinearMap x
  rw [he,stretch,real_inner_smul_left,tensor_sq,coord_left,Frame.dev] at hh
  change t * x 2 ^ 2 = q (P x) - q x at hh
  linarith only [hh]

theorem fixed_short : ∃ x ∈ Standard.Λ, q x = 4 ∧ x 2 = 0 := by
  let x := sqrt 2 • (basisVec 1 - basisVec 0)
  have hx : x ∈ shell4 := by
    simpa [x,basisVec] using (difference_num 1 (by decide)).mem
  have he := mem_sphere.mp hx
  exact ⟨x,he.1,he.2,by norm_num [x,basis_at,show (2:Ax) ≠ 1 by decide,show (2:Ax) ≠ 0 by decide]⟩

theorem stretch_packing (ht : 0 ≤ t) (he : err P.toLinearMap = stretch t) :
    packingRadius (deform P) = 1 := by
  have hp := deform_carries P
  apply le_antisymm
  · obtain ⟨x,hx,hq,hz⟩ := fixed_short
    have hv := stretch_q he x
    rw [hq,hz] at hv
    have hn : P x ≠ 0 := fun h => by rw [h,q_zero] at hv; norm_num at hv
    have hl := packing_le ((hp x).mp hx) hn
    unfold q at hv
    nlinarith only [hl,hv]
  apply packing_ge.mpr
  intro y hy hn
  obtain ⟨x,rfl⟩ := P.surjective y
  have hx := standard_min x ((hp x).mpr hy) (fun hz => hn (by rw [hz,map_zero]))
  have hh : 4 ≤ q (P x) := by
    rw [stretch_q he]; exact hx.trans (le_add_of_nonneg_right (by positivity))
  unfold q at hh
  nlinarith only [hh,norm_nonneg (P x)]

end
end Leech24.Stability
