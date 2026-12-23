import Leech24.Voronoi

/-!
# Maximizers on a hyperplane section

At any maximizer the objective lies in the span of the active
normals together with the section normal. Maximizing the strictly
convex squared norm over the maximizing set supplies a vertex.
-/
namespace Leech24.Voronoi
noncomputable section
open Module Filter
open scoped Topology RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d z : V} {a : ℝ}

def normals (L : Submodule ℤ V) (y p : V) : Submodule ℝ V :=
  Submodule.span ℝ (insert y (active L p))

def vertices (L : Submodule ℤ V) (y : V) (a : ℝ) :=
  {p ∈ slice L y a | normals L y p = ⊤}

def maximizes (S : Set V) (d p : V) : Prop := ∀ z ∈ S, ⟪d,z⟫ ≤ ⟪d,p⟫

theorem ortho_span {s : Set V} :
    u ∈ (Submodule.span ℝ s)ᗮ ↔ ∀ v ∈ s, ⟪v,u⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h v hv => h v (Submodule.subset_span hv), ?_⟩
  intro h v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]

theorem vertex_unique (hp : p ∈ vertices L y a) (hz : z ∈ slice L y a)
    (hi : active L p ⊆ active L z) : p = z := by
  have hm : p-z ∈ (normals L y p)ᗮ := by
    apply ortho_span.mpr
    rintro v (rfl | hv)
    · rw [inner_sub_right, hp.1.2, hz.2, sub_self]
    · rw [inner_sub_right, real_inner_comm p v, real_inner_comm z v]
      linarith [hv.2, (hi hv).2]
  rw [hp.2, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem vertices_finite (hc : CoversSq (L : Set V) 2) (y : V) (a : ℝ) :
    (vertices L y a).Finite := by
  refine Set.Finite.of_injOn (f := active L) (fun p hp => active_short hc hp.1.1)
    (fun _ hp _ hz he => vertex_unique hp hz.1 he.le) (short_finite L).powerset

theorem move (hc : CoversSq (L : Set V) 2) (hp : p ∈ slice L y a)
    (hu : u ∈ (normals L y p)ᗮ) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • u ∈ slice L y a := by
  have he := ortho_span.mp hu
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ short L, 2 * ⟪p + t • u, x⟫ ≤ q x := by
    apply (short_finite L).eventually_all.mpr
    intro x hx
    rcases (hp.1 x hx.1).eq_or_lt with hh | hh
    · have hz := he x (Set.mem_insert_of_mem _ (show x ∈ active L p from ⟨hx.1, hh⟩))
      exact Eventually.of_forall fun t => by
        rw [inner_add_left, real_inner_smul_left, real_inner_comm x u, hz, mul_zero, add_zero, hh]
    · have hcont : Continuous (fun t : ℝ => 2 * ⟪p + t • u, x⟫) :=
        continuous_const.mul ((continuous_const.add
          (continuous_id.smul continuous_const)).inner continuous_const)
      have hzero : 2 * ⟪p + (0 : ℝ) • u, x⟫ < q x := by simpa using hh
      exact ((hcont.continuousAt (x := 0)).eventually (gt_mem_nhds hzero)).mono
        fun _ h => h.le
  filter_upwards [ht] with t hh
  exact ⟨short_test hc hh, by
    rw [inner_add_right, real_inner_smul_right, he y (Set.mem_insert _ _), mul_zero,
      add_zero, hp.2]⟩

theorem move_both (hc : CoversSq (L : Set V) 2) (hp : p ∈ slice L y a)
    (hu : u ∈ (normals L y p)ᗮ) :
    ∃ t : ℝ, 0 < t ∧ p + t • u ∈ slice L y a ∧ p - t • u ∈ slice L y a := by
  have ht := (move hc hp hu).and (move hc hp (Submodule.neg_mem _ hu))
  have ht' := ht.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ⟨h₁, h₂⟩, h₀⟩ := (ht'.and self_mem_nhdsWithin).exists
  exact ⟨t, h₀, h₁, by rwa [smul_neg, ← sub_eq_add_neg] at h₂⟩

theorem max_normal (hc : CoversSq (L : Set V) 2) (hp : p ∈ slice L y a)
    (hm : maximizes (slice L y a) d p) : d ∈ normals L y p := by
  rw [← Submodule.orthogonal_orthogonal (normals L y p), Submodule.mem_orthogonal']
  intro u hu
  obtain ⟨t, ht, h₁, h₂⟩ := move_both hc hp hu
  have ha := hm _ h₁
  have hb := hm _ h₂
  rw [inner_add_right, real_inner_smul_right] at ha
  rw [inner_sub_right, real_inner_smul_right] at hb
  exact (mul_eq_zero.mp (by linarith : t * ⟪d,u⟫ = 0)).resolve_left ht.ne'

theorem max_at_vertex (hc : CoversSq (L : Set V) 2)
    (hs : (slice L y a).Nonempty) (d : V) :
    ∃ p ∈ vertices L y a, maximizes (slice L y a) d p := by
  have hK := slice_compact hc y a
  have hd : Continuous (fun p => ⟪d,p⟫) := continuous_const.inner continuous_id
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hs hd.continuousOn
  let T := (slice L y a) ∩ {p | ⟪d,p⟫ = ⟪d,z⟫}
  have ht : IsCompact T := hK.inter_right (isClosed_eq hd continuous_const)
  obtain ⟨p, hp, hq⟩ := ht.exists_isMaxOn ⟨z, hz, rfl⟩ continuous_q.continuousOn
  have hm : maximizes (slice L y a) d p := fun x hx => (hmax hx).trans_eq hp.2.symm
  refine ⟨p, ⟨hp.1, ?_⟩, hm⟩
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨t, hpos, h₁, h₂⟩ := move_both hc hp.1 hu
  have he := (Submodule.mem_orthogonal _ _).mp hu d (max_normal hc hp.1 hm)
  have hpz : ⟪d,p⟫ = ⟪d,z⟫ := hp.2
  have ha : q (p+t • u) ≤ q p := hq ⟨h₁, by
    rw [Set.mem_setOf_eq, inner_add_right, real_inner_smul_right, he, mul_zero, add_zero, hpz]⟩
  have hb : q (p-t • u) ≤ q p := hq ⟨h₂, by
    rw [Set.mem_setOf_eq, inner_sub_right, real_inner_smul_right, he, mul_zero, sub_zero, hpz]⟩
  by_contra hn
  have hh := q_parallelogram p (t • u)
  rw [q_smul] at hh
  linarith [mul_pos (sq_pos_of_pos hpos) (q_pos hn)]

end
end Leech24.Voronoi
