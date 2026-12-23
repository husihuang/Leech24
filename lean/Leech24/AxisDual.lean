import Leech24.AxisInverse
import Leech24.DualMinimum
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# No coordinate of an order-seven element can vanish on the torus
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {P : Space ≃L[ℝ] V} {L : Submodule ℤ V} {i : Ax}

def Represents (N : Submodule ℤ Space) (P : Space ≃L[ℝ] V) (L : Submodule ℤ V) :=
  ∀ x : Space, x ∈ N ↔ √2 • P x ∈ L

theorem Represents.onto (h : Represents N P L) (v : V) (hv : v ∈ L) :
    ∃ x ∈ N, √2 • P x = v := by
  let x := P.symm ((√2)⁻¹ • v)
  have he : √2 • P x = v := by
    rw [show P x = _ from P.apply_symm_apply _,smul_inv_smul₀ (by positivity)]
  exact ⟨x,(h _).mpr (he.symm ▸ hv),he⟩

theorem Represents.large (h : Represents N P L) (hm : MinSq (L : Set V) 4) :
    LargeImage N P.toLinearMap := by
  intro x hx hn
  have hv := hm _ ((h _).mp hx) (smul_ne_zero (by positivity)
    (show P x ≠ 0 by simpa using hn))
  rw [q_smul,sq_sqrt (by norm_num)] at hv
  change 2 ≤ q (P x)
  linarith

theorem axis_form [CompleteSpace V] (P : Space ≃L[ℝ] V) (i : Ax) :
    ∃ z : V, ∀ x : Space, ⟪z,P x⟫ = x i := by
  let f : V →L[ℝ] ℝ := (innerSL ℝ (basisVec i)).comp P.symm.toContinuousLinearMap
  obtain ⟨z,hz⟩ := (InnerProductSpace.toDual ℝ V).surjective f
  refine ⟨z,fun x => ?_⟩
  rw [← InnerProductSpace.toDual_apply,hz]
  change ⟪basisVec i,P.symm (P x)⟫ = _
  rw [P.symm_apply_apply,coord_left]

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Represents.no_axis (h : Represents N P L) (hN : ExactGrid N)
    (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hw : MetricWindow P.toLinearMap) (i : Ax) : ¬ Dual N ((2:ℝ) • basisVec i) := by
  intro hdual
  obtain ⟨z,hz⟩ := axis_form P i
  have hn : z ≠ 0 := by
    intro he
    have hh := hz (basisVec i)
    rw [he,inner_zero_left,basis_at,if_pos rfl] at hh
    exact zero_ne_one hh
  have hd : Dual L (√2 • z) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := h.onto y hy
    have ht := hdual x hx
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
      sq_sqrt (by norm_num),hz]
    rw [real_inner_smul_left,coord_left] at ht
    exact ht
  have hdim : finrank ℝ V = 24 := by
    rw [← P.toLinearEquiv.finrank_eq]
    simp [Space,Ax]
  have he := dual_minimum hdim hm hc hd (smul_ne_zero (by positivity) hn)
  rw [q_smul,sq_sqrt (by norm_num)] at he
  linarith [axis_inverse hN (h.large hm) hw P.surjective hz]

end
end Leech24.Frame
