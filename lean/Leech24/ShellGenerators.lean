import Leech24.ShortSet

/-!
# The generating vectors from (D2) are minimal vectors
-/
namespace Leech24.Stability
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Packing Finset
open Real (sqrt)

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {P T U : Space ≃L[ℝ] Space} {x y z : Space} {b a r : ℝ}

open Frame.Shell Rigidity Extraction
variable {v w : Space}

open Cycles
def ShortNum (z : ZVec) := CheckSite z ∧ dot z z = 32
instance (z : ZVec) : Decidable (ShortNum z) := by unfold ShortNum; infer_instance

theorem site_inner (z w : ZVec) :
    ⟪siteNum z,siteNum w⟫ = (dot z w : ℝ)/8 := by
  rw [siteNum,siteNum,real_inner_smul_left,real_inner_smul_right,iv_inner]
  field_simp
  rw [Real.sq_sqrt (by norm_num),mul_comm]

theorem ShortNum.mem {t : ℤ} {c : Word} {z : ZVec} (h : ShortNum (leechNum t c z)) :
    sqrt 2 • ((t:ℝ) • quarter 0 + half c + iv z) ∈ shell4 := by
  rw [← leechPoint_eq]
  change siteNum (leechNum t c z) ∈ shell4
  apply mem_sphere.mpr
  refine ⟨site_mem _ h.1,?_⟩
  rw [q,← real_inner_self_eq_norm_sq,site_inner,h.2]
  norm_num

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

theorem difference_num :
    ∀ i : Ax, i ≠ 0 → ShortNum (leechNum 0 0 (unitZ i - unitZ 0)) := by decide +kernel

theorem pair_num : ShortNum (leechNum 0 0 (unitZ 0 + unitZ 1)) := by decide +kernel

theorem octad_num : ∀ i, ShortNum (leechNum 0 (poly i) 0) := by decide +kernel

theorem extra_num : ShortNum (leechNum 1 0 (-unitZ 0)) := by decide +kernel

end
end Leech24.Stability
