import Leech24.Facet

/-!
# The balancing step of Section 1.2

We count *all* active inequalities and include zero and the face vector
in the two groups. The path argument needs no basis exchange at a
nonsimple vertex. Two vertices witnessing an attempted change of type
would have at most 11 + 12 common active points, whereas the objective
on the path forces at least 24.
-/
namespace Leech24.Voronoi
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {w p z : V}

def part (L : Submodule ℤ V) (B : V → Prop) (p : V) := {x ∈ active L p | B x}

theorem split_count (B : V → Prop) (hf : (active L p).Finite) (hg : (active L z).Finite) :
    (active L p ∩ active L z).ncard ≤
      (part L B p).ncard + (part L (fun x => ¬ B x) z).ncard := by
  have ht : active L p ∩ active L z ⊆ part L B p ∪ part L (fun x => ¬ B x) z := by
    intro x hx
    by_cases h : B x
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.2, h⟩
  have h₁ : (part L B p).Finite := hf.subset (fun _ h => h.1)
  have h₂ : (part L (fun x => ¬ B x) z).Finite := hg.subset (fun _ h => h.1)
  exact (Set.ncard_le_ncard ht (h₁.union h₂)).trans (Set.ncard_union_le _ _)

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem part_finite (hc : CoversSq (L : Set V) 2) (B : V → Prop) (hp : p ∈ cell L) :
    (part L B p).Finite := (active_finite hc hp).subset fun _ h => h.1

theorem part_reflect (hc : CoversSq (L : Set V) 2) (hw : w ∈ L) (hp : p ∈ face L w)
    (B : V → Prop) (hB : ∀ x ∈ L, B x → ¬ B (w-x)) :
    (part L B p).ncard ≤ (part L (fun x => ¬ B x) (w-p)).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun x => w-x) (fun x hx =>
    ⟨reflect_active hw hp hx.1, hB x hx.1.1 hx.2⟩)
    (fun _ _ _ _ he => sub_right_injective he) (part_finite hc _ (reflect_mem hw hp).1)

theorem balanced (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hw : w ∈ L) (hq : q w ≤ 8)
    (B : V → Prop) (hB : ∀ x ∈ L, B (w-x) ↔ ¬ B x) :
    ∃ p ∈ corners L w, 12 ≤ (part L B p).ncard ∧ 13 ≤ (part L (fun x => ¬ B x) p).ncard := by
  let lo := part L B
  let hi := part L (fun x => ¬ B x)
  let A := {p ∈ corners L w | (lo p).ncard ≤ 11}
  let C := {p ∈ corners L w | (hi p).ncard ≤ 12}
  have hf : (corners L w).Finite := vertices_finite hc _ _
  have hA : A.Finite := hf.subset fun _ h => h.1
  have hC : C.Finite := hf.subset fun _ h => h.1
  have hface : (face L w).Nonempty := ⟨_, face_midpoint hm hw hq⟩
  have hcount (p : V) (hp : p ∈ corners L w) : 25 ≤ (lo p).ncard + (hi p).ncard := by
    have hf' := active_finite hc hp.1.1
    have h := split_count B hf' hf'
    rw [Set.inter_self] at h
    have h' := facet_count hc hp (face_active hw hp.1)
    rw [hd] at h'
    exact h'.trans h
  by_contra hn
  have hcover (p : V) (hp : p ∈ corners L w) : p ∈ A ∨ p ∈ C := by
    by_cases h : (lo p).ncard ≤ 11
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, le_of_not_gt fun ht => hn ⟨p, hp, by change 12 ≤ (lo p).ncard; omega, ht⟩⟩
  have href (p : V) (hp : p ∈ corners L w) : (lo p).ncard ≤ (hi (w-p)).ncard :=
    part_reflect hc hw hp.1 B (fun x hx h h' => ((hB x hx).mp h') h)
  have href' (p : V) (hp : p ∈ corners L w) : (hi (w-p)).ncard ≤ (lo p).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => w-x) ?_
      (fun _ _ _ _ he => sub_right_injective he) (part_finite hc _ hp.1.1)
    intro x hx
    have ha := reflect_active hw (reflect_mem hw hp.1) hx.1
    rw [sub_sub_cancel] at ha
    exact ⟨ha, (hB x hx.1.1).mpr hx.2⟩
  obtain ⟨d,T,hT,hdT,hnT,havoid⟩ := objective_path hd (short_finite L)
  have hU : T ⊆ supporting (face L w) A ∪ supporting (face L w) C := by
    intro u _
    obtain ⟨p,hp,hmax⟩ := max_at_vertex hc hface u
    exact (hcover p hp).imp (fun h => ⟨p,h,hmax⟩) (fun h => ⟨p,h,hmax⟩)
  have hboth : (T ∩ supporting (face L w) A).Nonempty ∧
      (T ∩ supporting (face L w) C).Nonempty := by
    obtain ⟨p,hp,hmax⟩ := max_at_vertex hc hface d
    have hp' := reflect_corner hw hp
    have hmax' := reflect_max hw hmax
    rcases hcover p hp with h | h
    · have hh : w-p ∈ C := ⟨hp', (href' p hp).trans (h.2.trans (by decide))⟩
      exact ⟨⟨d,hdT,p,h,hmax⟩, ⟨-d,hnT,w-p,hh,hmax'⟩⟩
    · have hh : w-p ∈ A := by
        refine (hcover _ hp').resolve_right fun h' => ?_
        have h1 : (hi p).ncard ≤ 12 := h.2
        have h2 : (hi (w-p)).ncard ≤ 12 := h'.2
        have h3 := href p hp
        have h4 := hcount p hp
        omega
      exact ⟨⟨-d,hnT,w-p,hh,hmax'⟩, ⟨d,hdT,p,h,hmax⟩⟩
  obtain ⟨u, hu, ⟨p, hp, hm₁⟩, z, hz, hm₂⟩ :=
    isPreconnected_closed_iff.mp hT _ _ (supporting_closed _ hA) (supporting_closed _ hC)
      hU hboth.1 hboth.2
  have hmin := common_count hc hw hp.1.1 hz.1.1 hm₁ hm₂ (havoid u hu)
  have hlim := hmin.trans (split_count B (active_finite hc hp.1.1.1) (active_finite hc hz.1.1.1))
  exact absurd (hlim.trans (Nat.add_le_add hp.2 hz.2)) (by decide)

end
end Leech24.Voronoi
