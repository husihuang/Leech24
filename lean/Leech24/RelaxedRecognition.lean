import Leech24.TraceIsometry
import Leech24.RelaxedDual

/-!
# Dual-axis exclusion and recognition with the relaxed cover
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Real
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup G] [Finite G] [Fintype (twoPart G)]
  {N : Submodule ℤ Space} {L : Submodule ℤ V} {P : Space ≃L[ℝ] V}

theorem Represents.relaxed_no_axis [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : Represents N P L) (hN : ExactGrid N)
    (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2.000001)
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
  have he := Relaxed.dual_minimum hdim hm hc hd (smul_ne_zero (by positivity) hn)
  rw [q_smul,sq_sqrt (by norm_num)] at he
  linarith [axis_inverse hN (h.large hm) hw P.surjective hz]


theorem relaxed_recognition [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : Represents N P L) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2.000001)
    (hN : ExactGrid N) (proj : Projection grid N G)
    (hl : 6144 < Nat.card G) (hu : Nat.card G < 10240)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : proj.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hw : MetricWindow P.toLinearMap) :
    Nat.card G = 8192 ∧ ∃ U : Space ≃ₗᵢ[ℝ] Space,
      Carries (U.symm.toContinuousLinearEquiv.trans P) L := by
  obtain ⟨he,_,hg,hs⟩ := equation_B1 hN proj hl hu hd hℓ hj (h.large hm) hw
    (h.relaxed_no_axis hN hm hc hw)
  obtain ⟨U,hU⟩ := identify_grid hg hs
  exact ⟨he,U,identify_transformed h U hU⟩

end
end Leech24.Frame
