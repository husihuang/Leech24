import Leech24.LongCount
import Mathlib.Data.Finset.Powerset

/-!
# The input and output families of (7)

The size-four and size-three selections are finite subsets, so no
order on short vectors or choice of orientations enters their count.
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

open Quad

def Quad.finLabels (x : Quad V) : Finset (Set V) := {pair x.a,pair x.b,pair x.c,pair x.d}

omit [InnerProductSpace ℝ V] in
@[simp] theorem coe_finLabels (x : Quad V) : (x.finLabels : Set (Set V)) = x.labels := by
  simp [finLabels, labels]

theorem subset_two (L : Submodule ℤ V) (U T : Finset (Finset (Set V)))
    (h : ∀ s ∈ U, ∃ t ∈ T, (s : Set (Set V)) ∈ inputs L t) :
    U.card ≤ T.card * 2 := by
  let f (t : Finset (Set V)) := U.filter fun s : Finset (Set V) => (s : Set (Set V)) ∈ inputs L t
  have hs : U ⊆ T.biUnion f := by
    intro s hs
    obtain ⟨t,ht,hi⟩ := h s hs
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr ⟨hs,hi⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  have hf (t : Finset (Set V)) : (f t).card ≤ 2 := by
    obtain ⟨hfin,hcard⟩ := reverse_multiplicity L t
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard_of_injOn (s := (f t : Set (Finset (Set V)))) (fun s : Finset (Set V) => (s : Set (Set V)))
      (fun _ hs => (Finset.mem_filter.mp hs).2) (fun _ _ _ _ he => Finset.coe_injective he)
      hfin).trans hcard
  simpa only [Finset.sum_const, smul_eq_mul] using
    (Finset.sum_le_sum (s := T) fun t _ => hf t)

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

def eligible (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) (c : Set V) :=
  ((longs L g 5 c).powersetCard 4).filter fun s => ∑ l ∈ s, dev l < 8*g

def targets (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) (c : Set V) :=
  ((longs L g 6 c).powersetCard 3).image (fun s => insert c s)

def sources (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) :=
  (centers L).filter fun c => -dev c < 2*g

def receivers (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) :=
  (centers L).filter fun c => 2*g ≤ -dev c ∧ -dev c < 4*g

theorem long_link {k : Set V} (hl : l ∈ longs L g r c) (hk : k ∈ longs L g r c)
    (he : l ≠ k) : Bond L (rep l) (rep k) := by
  obtain ⟨⟨ha,h₁⟩,hc,_⟩ := mem_long.mp hl
  obtain ⟨⟨hb,h₂⟩,hd,_⟩ := mem_long.mp hk
  exact ⟨h₁,h₂,hc.symm.trans hd,fun h => he (ha.symm.trans (h.trans hb))⟩

theorem eligible_quad {s : Finset (Set V)} (hs : s ∈ eligible L g c) :
    ∃ x : Quad V, Good L x ∧ positive g x ∧ x.total < 8*g ∧ x.labels = (s : Set (Set V)) := by
  obtain ⟨hs',ht⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs'
  obtain ⟨a,b,d,e,hab,had,hae,hbd,hbe,hde,rfl⟩ := Finset.card_eq_four.mp hcard
  have ha := hsub (show a ∈ ({a,b,d,e} : Finset (Set V)) by simp)
  have hb := hsub (show b ∈ ({a,b,d,e} : Finset (Set V)) by simp)
  have hd := hsub (show d ∈ ({a,b,d,e} : Finset (Set V)) by simp)
  have he := hsub (show e ∈ ({a,b,d,e} : Finset (Set V)) by simp)
  refine ⟨mk (rep a) (rep b) (rep d) (rep e),
    ⟨long_link ha hb hab, long_link ha hd had, long_link ha he hae,
     long_link hb hd hbd, long_link hb he hbe, long_link hd he hde⟩,
    ⟨(mem_long.mp ha).2.2.1, (mem_long.mp hb).2.2.1, (mem_long.mp hd).2.2.1,
     (mem_long.mp he).2.2.1⟩, ?_, ?_⟩
  · simp [hab,had,hae,hbd,hbe,hde] at ht
    change dev a + dev b + dev d + dev e < 8*g
    linarith
  · simp only [labels,(mem_long.mp ha).1.1,(mem_long.mp hb).1.1,(mem_long.mp hd).1.1,
      (mem_long.mp he).1.1,Finset.coe_insert,Finset.coe_singleton]

theorem eligible_disjoint (hm : MinSq (L : Set V) 4) (g : ℝ) :
    (sources L g).toSet.PairwiseDisjoint (eligible L g) := by
  intro c hc d hd hne
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨h₁,hc'⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1
  have h₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact hne (center_unique hm (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1
    ((mem_long.mp (h₁ hl)).2.1.trans (mem_long.mp (h₂ hl)).2.1.symm))


end
end Leech24.Switch
