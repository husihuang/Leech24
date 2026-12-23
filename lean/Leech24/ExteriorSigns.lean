import Leech24.FrameSigns

/-!
# Scaling the actual torus representatives and preserving admissibility
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {w a c : Word}

theorem base_twice (w a : Word) :
    basePoint w a + basePoint w a = half w - iv (bits a) := by
  rw [basePoint,← two_smul ℝ,smul_sub,smul_smul,two_smul,half_double]
  norm_num

theorem base_ne (hw : w ≠ 0) (a : Word) (z : ZVec) : basePoint w a + iv z ≠ 0 := by
  intro h
  have he := base_twice w a
  rw [eq_neg_of_add_eq_zero_left h] at he
  apply hw
  apply half_unique (z := bits a - (z+z))
  rw [half_zero,sub_zero,map_sub,map_add,sub_eq_iff_eq_add.mp he.symm]
  abel

theorem base_scaled (w a : Word) :
    (4:ℝ) • basePoint w a = stripe (supp w) a - (2:ℝ) • iv (mask (exterior w a)) := by
  ext i
  rw [PiLp.smul_apply,PiLp.sub_apply,stripe_at,PiLp.smul_apply,iv_at,mask_at]
  simp only [basePoint,half,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,iv_at,spin,
    exterior,Finset.mem_inter,Finset.mem_compl,mem_supp]
  rcases bits_cases a i with h|h <;> rcases bits_cases w i with he|he <;> norm_num [h,he]

theorem exterior_same (a : Word) (hc : supp c ⊆ supp w) :
    exterior w (a+c) = exterior w a := by
  ext i
  simp only [exterior,Finset.mem_inter,Finset.mem_compl]
  by_cases hi : i ∈ supp w
  · simp [hi]
  have he : c i = 0 := by_contra fun h => hi (hc (coord_supp.mpr h))
  simp only [coord_supp,Pi.add_apply,he,add_zero]

theorem base_translate (hw : w ≠ 0) (hF : LargeImage N F)
    {z : ZVec} (hx : basePoint w a + iv z ∈ N) :
    32 ≤ q (F (stripe (supp w) a - (2:ℝ) • iv (mask (exterior w a)) + (4:ℝ) • iv z)) := by
  rw [← base_scaled,← smul_add,map_smul,q_smul]
  linarith [hF _ hx (base_ne hw _ _)]

def outerVec (F : Space →ₗ[ℝ] V) (i : Ax) := (-2:ℝ) • F (basisVec i)

theorem outer_sum (F : Space →ₗ[ℝ] V) (s : Finset Ax) :
    ∑ i ∈ s, outerVec F i = (-2:ℝ) • F (iv (mask s)) := by
  simp only [outerVec,← Finset.smul_sum,mask,map_sum,basisVec]

theorem exterior_signs (hw : BlockWord N w) (hF : LargeImage N F)
    (ha : ModIn N (basePoint w a)) :
    ∃ m, SignLower (outerVec F) (exterior w a) (F (stripe (supp w) a)) m 32 := by
  obtain ⟨z,hz⟩ := ha
  refine ⟨tot z,fun t _ ht => ?_⟩
  have hh : basePoint w a + iv (mask t) ∈ N := by
    rw [hw.exact_grid.competing _ hz,tot_mask]
    exact ht
  have hv := base_translate hw.nonzero hF hh
  rw [map_add,map_sub,map_smul,map_smul] at hv
  rw [signSum,outer_sum,outer_sum]
  convert hv using 2
  module

end
end Leech24.Frame
