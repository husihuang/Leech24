import Leech24.ThinSwitch

/-!
# Transfer and multiplicity bounds under the parity condition
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {v : V} {g r : ℝ}

open Quad
variable {c : Set V}
variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem switch_to_receiver_thin (hm : MinSq (L : Set V) 4) (hc : Thin L)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g)
    {s : Finset (Set V)} (hs : s ∈ eligible L g c) :
    ∃ t ∈ (receivers L g).biUnion (targets L g), (s : Set (Set V)) ∈ inputs L t := by
  obtain ⟨x,hx,hp,ht,he⟩ := eligible_quad hs
  obtain ⟨y,hy,ht',hy',_,_,h₁,h₂,_⟩ := switching_depth_thin hm hc hg hgap hx hp ht
  have ht'' : y.E.total < 8*g := by rwa [total_E, ht']
  obtain ⟨ha,hb⟩ := received hm hg hg' hy'.E ht'' h₁ (by linarith)
  refine ⟨y.E.finLabels, Finset.mem_biUnion.mpr ⟨_,ha,hb⟩, y, hy', hy.trans he, ?_⟩
  rw [coe_finLabels,choices]
  exact Set.mem_insert _ _

theorem qualifying_count_thin (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : Thin L) (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g) :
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
    exact switch_to_receiver_thin hm hc hg hg' hgap he
  · omega


theorem equation7_thin (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : Thin L) (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g) :
    ∑ c ∈ sources L g, quota L g c ≤ 4048 * ((receivers L g).card : ℝ) := by
  calc
    _ ≤ ∑ c ∈ sources L g, ((eligible L g c).card : ℝ) := by
      refine Finset.sum_le_sum fun c h => ?_
      rw [← favorable_eligible hg]
      exact Q_favorable (five_count hd hm hg hg' (Finset.mem_filter.mp h).1)
        (fun _ hl => (score_bounds hg hl).2)
    _ ≤ _ := by exact_mod_cast qualifying_count_thin hd hm hc hg hg' hgap


theorem total_cost_thin (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : Thin L) (hg : 0 < g) (hg' : g ≤ 0.08)
    (hgap : Gap L g) {a : Coeff} (ha : a.Valid) :
    0 ≤ ∑ c ∈ centers L, cost L g a c := by
  refine le_trans ?_ (Finset.sum_le_sum fun c h => cost_lower hd hm hg hg' hgap ha h)
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonpos_left (equation7_thin hd hm hc hg hg' hgap) ha.2.1
  unfold sources receivers at hh
  linarith


theorem cluster_cover_thin (hm : MinSq (L : Set V) 4) (hc : Thin L)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g)
    (hv : v ∈ L) (hv₀ : v ≠ 0) (hq : q v < 8 + 5*g) :
    pair v ∈ (centers L).biUnion (cluster L g) := by
  apply Finset.mem_biUnion.mpr
  rcases hgap _ hv with hneg | hpos
  · exact ⟨_,center_of_short hv hv₀ (by linarith),Finset.mem_insert_self _ _⟩
  obtain ⟨u,hu,he,ht⟩ := hc hv
  have hu₀ : u ≠ 0 := by
    rintro rfl
    linarith [zero_class_bound hm he hv₀]
  have hs : δ u < 0 := by
    rcases hgap _ hu with h | h
    · linarith
    · unfold δ at h
      linarith
  refine ⟨pair u,center_of_short hu hu₀ hs,Finset.mem_insert_of_mem ?_⟩
  exact long_of_pair hu hv he.symm hpos (by unfold δ; linarith)

theorem equation8_thin (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : Thin L) (hg : 0 < g) (hg' : g ≤ 0.08)
    (hgap : Gap L g) {a : Coeff} (ha : a.Valid) :
    ∃ b : ℝ, 0 ≤ b ∧ HasSum (fun v : L => a.radial g (q v.val)) b := by
  let s := (centers L).biUnion (cluster L g)
  have hs (l) (hl : l ∈ s) : ClassLine L l ∧ rep l ≠ 0 := by
    obtain ⟨c,h₁,h₂⟩ := Finset.mem_biUnion.mp hl
    exact (in_cluster hg h₁ h₂).1
  have hf (v) (hv : v ∈ L) (hn : pair v ∉ s) : a.radial g (q v) = 0 := by
    by_cases h₀ : v = 0
    · simp [h₀,Coeff.radial]
    have hle : ¬ q v < 8+5*g := fun h => hn (cluster_cover_thin hm hc hg hg' hgap hv h₀ h)
    rw [Coeff.radial,if_neg (q_pos h₀).ne',if_neg (by linarith : ¬ q v < 8),if_neg hle]
  refine ⟨_,?_,radial_labels s (a.radial g) hs hf⟩
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  unfold s
  rw [Finset.sum_biUnion (cluster_disjoint hm hg)]
  rw [Finset.sum_congr rfl (fun c h => cluster_sum hg h a)]
  exact total_cost_thin hd hm hc hg hg' hgap ha

end
end Leech24.Switch
