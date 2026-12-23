import Leech24.SwitchFamilies

/-!
# Counting actual qualifying quadruples across all parity classes

Each target is a short line and an unordered three-subset of the
long lines in its class. Its full reverse fiber has size at most two.
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

open Quad

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem received {y : Quad V} (hm : MinSq (L : Set V) 4)
    (hg : 0 < g) (hg' : g ≤ 0.08) (h : Good L y) (ht : y.total < 8*g)
    (ha : 2*g ≤ -δ y.a) (ha' : -δ y.a < 4*g) :
    pair y.a ∈ receivers L g ∧ y.finLabels ∈ targets L g (pair y.a) := by
  have hn : y.a ≠ 0 := by
    intro he
    unfold δ at ha'
    rw [he,q_zero] at ha'
    linarith
  have hc := center_of_short h.ab.left hn (by linarith)
  refine ⟨Finset.mem_filter.mpr ⟨hc, by rw [dev_pair]; exact ⟨ha,ha'⟩⟩,?_⟩
  have hb := h.ab.sum_ge hm
  have hc' := h.ac.sum_ge hm
  have hd := h.ad.sum_ge hm
  unfold total at ht
  have h₁ := long_of_pair (r := 6) (g := g) h.ab.left h.ab.right h.ab.same
    (by linarith) (by linarith)
  have h₂ := long_of_pair (r := 6) (g := g) h.ac.left h.ac.right h.ac.same
    (by linarith) (by linarith)
  have h₃ := long_of_pair (r := 6) (g := g) h.ad.left h.ad.right h.ad.same
    (by linarith) (by linarith)
  refine Finset.mem_image.mpr ⟨{pair y.b,pair y.c,pair y.d},Finset.mem_powersetCard.mpr
    ⟨?_, Finset.card_eq_three.mpr ⟨_,_,_,h.bc.ne,h.bd.ne,h.cd.ne,rfl⟩⟩, rfl⟩
  exact Finset.insert_subset h₁ (Finset.insert_subset h₂ (Finset.singleton_subset_iff.mpr h₃))

theorem switch_to_receiver (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g)
    {s : Finset (Set V)} (hs : s ∈ eligible L g c) :
    ∃ t ∈ (receivers L g).biUnion (targets L g), (s : Set (Set V)) ∈ inputs L t := by
  obtain ⟨x,hx,hp,ht,he⟩ := eligible_quad hs
  obtain ⟨y,hy,ht',hy',_,_,h₁,h₂,_⟩ := switching_depth hm hc hg hgap hx hp ht
  have ht'' : y.E.total < 8*g := by rwa [total_E, ht']
  obtain ⟨ha,hb⟩ := received hm hg hg' hy'.E ht'' h₁ (by linarith)
  refine ⟨y.E.finLabels, Finset.mem_biUnion.mpr ⟨_,ha,hb⟩, y, hy', hy.trans he, ?_⟩
  rw [coe_finLabels,choices]
  exact Set.mem_insert _ _

theorem targets_card (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hc : c ∈ centers L) :
    (targets L g c).card ≤ 2024 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_powersetCard]
  exact (Nat.choose_le_choose 3 (long_count hd hm hg hg' hc)).trans (by decide)

theorem qualifying_count (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g) :
    ∑ c ∈ sources L g, (eligible L g c).card ≤ 4048 * (receivers L g).card := by
  rw [← Finset.card_biUnion (eligible_disjoint hm g)]
  have hl : ((receivers L g).biUnion (targets L g)).card ≤ (receivers L g).card * 2024 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa only [Finset.sum_const, smul_eq_mul] using
      (Finset.sum_le_sum (s := receivers L g) fun c h =>
        targets_card hd hm hg hg' (Finset.mem_filter.mp h).1)
  refine le_trans (subset_two L _ ((receivers L g).biUnion (targets L g)) ?_) ?_
  · intro s hs
    obtain ⟨c,_,he⟩ := Finset.mem_biUnion.mp hs
    exact switch_to_receiver hm hc hg hg' hgap he
  · omega


end
end Leech24.Switch
