import Leech24.SectionSites

/-!
# A short orthogonal shift and a quadratic estimate for its cost
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

open Leech24.Dual
variable [FiniteDimensional ℝ V] [DiscreteTopology L]
variable {v : V}

omit [DiscreteTopology L] in
theorem missing_normal {U : Set V} (h : Submodule.span ℝ U ≠ ⊤) (p : V) :
    ∃ v, q v = 1 ∧ 0 ≤ ⟪v,p⟫ ∧ ∀ x ∈ U, ⟪v,x⟫ = 0 := by
  rw [ne_eq,← Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff] at h
  push_neg at h
  obtain ⟨a,ha,hn⟩ := h
  let b := ‖a‖⁻¹ • a
  have hq : q b = 1 := by
    simp [q,b,norm_smul,norm_ne_zero_iff.mpr hn]
  have hb (x) (hx : x ∈ U) : ⟪b,x⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp
      (Submodule.smul_mem _ ‖a‖⁻¹ ha) _ (Submodule.subset_span hx)
  rcases le_total 0 ⟪b,p⟫ with hp|hp
  · exact ⟨b,hq,hp,hb⟩
  exact ⟨-b,by rw [q_neg,hq],by rw [inner_neg_left]; exact neg_nonneg.mpr hp,
    fun x hx => by rw [inner_neg_left,hb x hx,neg_zero]⟩

omit [DiscreteTopology L] [FiniteDimensional ℝ V] in
theorem shift_bound (x v : V) (a r : ℝ) :
    a*q x ≤ (a+1)*q (x-r • v) + a*(a+1)*r^2*q v := by
  have hh := q_nonneg (x - ((a+1)*r) • v)
  rw [q_sub,real_inner_smul_right,q_smul] at hh ⊢
  linarith only [hh]

omit [DiscreteTopology L] in
theorem Sites.extra (h : Sites L p s) (hd : finrank ℝ V = 24)
    (hc : CoversSq (L : Set V) 2.000001) (hp : 2-0.000013 < q p) :
    ∃ z ∈ L, z ∉ s ∧ q (z-p) ≤ 2.011 := by
  have hl : Submodule.span ℝ (s : Set V) ≠ ⊤ := by
    intro he
    have hf := (s.finite_toSet).diff (t := {(0:V)})
    have hh := span_card hf ((span_remove_origin _).trans he)
    have hu := Set.ncard_diff_singleton_add_one
      (show (0:V) ∈ (s : Set V) from h.2.2.1) (s.finite_toSet)
    rw [Set.ncard_coe_finset,h.2.1] at hu
    rw [hd] at hh
    omega
  obtain ⟨v,hv,hvp,he⟩ := missing_normal hl p
  obtain ⟨z,hz,ht⟩ := hc (p+(0.0038:ℝ) • v)
  rw [q_sub_comm,← sub_sub] at ht
  refine ⟨z,hz,?_,?_⟩
  · intro hzs
    have heq := (active_iff.mp (h.2.2.2 z hzs)).2
    rw [q_sub,heq,q_smul,hv,real_inner_smul_right,real_inner_comm,
      inner_sub_right,he z hzs] at ht
    linarith only [hvp,hp,ht]
  have hh := shift_bound (z-p) v 372 0.0038
  rw [hv] at hh
  linarith only [ht,hh]

end
end Leech24.Relaxed
