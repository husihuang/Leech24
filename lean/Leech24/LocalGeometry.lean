import Leech24.Geometry
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Active points at a covering center

Local finiteness supplies uniform control of all inactive points in a
neighborhood. No differentiability of the distance to the nearest
site is required. The conclusion is stronger than linear spanning.
-/
namespace Leech24
noncomputable section
open Filter Metric
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] {L : Submodule ℤ V}
variable {x v w u : V} {r : ℝ}

theorem continuous_q : Continuous (q : V → ℝ) := continuous_norm.pow 2

def FiniteBalls (S : Set V) := ∀ R : ℝ, {v ∈ S | q v ≤ R}.Finite

theorem FiniteBalls.subset {S T : Set V} (h : FiniteBalls T) (hst : S ⊆ T) : FiniteBalls S :=
  fun R => (h R).subset (fun _ hu => ⟨hst hu.1, hu.2⟩)

theorem finite_balls [ProperSpace V] (L : Submodule ℤ V) [DiscreteTopology L] :
    FiniteBalls (L : Set V) := by
  intro R
  letI : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hc : IsClosed (L : Set V) := AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)
  apply (Metric.finite_isBounded_inter_isClosed
    (isBounded_closedBall (x := (0 : V)) (r := Real.sqrt R)) hc).subset
  intro v hv
  refine ⟨?_, hv.1⟩
  rw [mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le hv.2

theorem SameClass.refl (v : V) : SameClass L v v := ⟨0, L.zero_mem, by simp⟩

theorem SameClass.symm (h : SameClass L v w) : SameClass L w v := by
  obtain ⟨z, hz, h⟩ := h
  exact ⟨-z, L.neg_mem hz, by rw [← neg_sub, h, neg_add]⟩

theorem SameClass.trans (a : SameClass L v w) (b : SameClass L w u) : SameClass L v u := by
  obtain ⟨z, hz, h⟩ := a
  obtain ⟨t, ht, g⟩ := b
  refine ⟨z+t, L.add_mem hz ht, ?_⟩
  rw [show v - u = v - w + (w - u) by abel, h, g]
  abel

theorem SameClass.neg (h : SameClass L v w) (hw : w ∈ L) : SameClass L v (-w) :=
  h.trans ⟨w, hw, by abel⟩

theorem SameClass.add (a : SameClass L x v) (b : SameClass L w u) :
    SameClass L (x + w) (v + u) := by
  obtain ⟨z, hz, h⟩ := a
  obtain ⟨t, ht, g⟩ := b
  refine ⟨z+t, L.add_mem hz ht, ?_⟩
  rw [show x + w - (v + u) = (x - v) + (w - u) by abel, h, g]
  abel

def paritySet (L : Submodule ℤ V) (v : V) : Set V := {w | w ∈ L ∧ SameClass L v w}

variable [InnerProductSpace ℝ V]

theorem parity_covers (hc : CoversSq (L : Set V) r) (hv : v ∈ L) :
    CoversSq (paritySet L v) (4 * r) := by
  intro x
  obtain ⟨z, hz, hd⟩ := hc ((2⁻¹ : ℝ) • (v - x))
  refine ⟨v - (z + z), ⟨L.sub_mem hv (L.add_mem hz hz), z, hz, by abel⟩, ?_⟩
  have he : v - (z + z) - x = (2 : ℝ) • ((2⁻¹ : ℝ) • (v - x) - z) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, two_smul]
    abel
  rw [q_sub_comm, he, q_smul]
  linarith

/-- For all sufficiently small displacements, only active points can
still meet the original covering bound. -/
theorem active_eventually {S : Set V} (hfin : FiniteBalls S)
    (hr : ∀ v ∈ S, r ≤ q v) (x : V) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ S, q (v - t • x) ≤ r → q v = r := by
  let W := {v ∈ S | q v ≤ 2 * (r + 1)}
  have hw : W.Finite := hfin _
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ W, q (v - t • x) ≤ r → q v = r := by
    apply hw.eventually_all.mpr
    intro v hv
    rcases (hr v hv.1).eq_or_lt with heq | hlt
    · exact Eventually.of_forall fun _ _ => heq.symm
    have hg : Continuous (fun t : ℝ => q (v - t • x)) :=
      continuous_q.comp (continuous_const.sub (continuous_id.smul continuous_const))
    have hh : r < q (v - (0 : ℝ) • x) := by simpa using hlt
    exact ((hg.continuousAt (x := 0)).eventually (lt_mem_nhds hh)).mono
      fun _ h hle => False.elim (not_le.mpr h hle)
  have hq : ∀ᶠ t : ℝ in 𝓝 0, q (t • x) < 1 := by
    have hg : Continuous (fun t : ℝ => q (t • x)) :=
      continuous_q.comp (continuous_id.smul continuous_const)
    exact (hg.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp))
  filter_upwards [he, hq] with t ht hs
  intro v hv hd
  refine ht v ⟨hv, ?_⟩ hd
  have ha := q_parallelogram (v - t • x) (t • x)
  rw [sub_add_cancel] at ha
  linarith [q_nonneg (v - t • x - t • x)]

theorem active_positive {S : Set V} (hfin : FiniteBalls S)
    (hc : CoversSq S r) (hr : ∀ v ∈ S, r ≤ q v) (hx : x ≠ 0) :
    ∃ v ∈ S, q v = r ∧ 0 < ⟪v, x⟫ := by
  have he := (active_eventually hfin hr x).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht, ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have hpos : 0 < t := ht'
  obtain ⟨v, hv, hd⟩ := hc (t • x)
  rw [q_sub_comm] at hd
  have hr' := ht v hv hd
  refine ⟨v, hv, hr', ?_⟩
  rw [q_sub, real_inner_smul_right, q_smul] at hd
  have hp := mul_pos (sq_pos_of_pos hpos) (q_pos hx)
  exact pos_of_mul_pos_right (by linarith : 0 < t * ⟪v, x⟫) hpos.le

theorem active_span [FiniteDimensional ℝ V] {S : Set V} (hfin : FiniteBalls S)
    (hc : CoversSq S r) (hr : ∀ v ∈ S, r ≤ q v) :
    Submodule.span ℝ {v ∈ S | q v = r} = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  obtain ⟨v, hv, he, hp⟩ := active_positive hfin hc hr hn
  exact hp.ne' ((Submodule.mem_orthogonal _ _).mp hx v (Submodule.subset_span ⟨hv, he⟩))

end
end Leech24
