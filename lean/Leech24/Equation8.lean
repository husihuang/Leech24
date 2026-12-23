import Leech24.ClassCosts
import Leech24.FiniteRadial

/-!
# From coefficient inequalities to the global radial inequality

Both signs are counted and the radial value at the origin is zero.
The final statement is a convergent sum over the actual lattice.
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

def cluster (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) (c : Set V) :=
  insert c (longs L g 5 c)

theorem in_cluster (hg : 0 < g) (hc : c ∈ centers L) (hl : l ∈ cluster L g c) :
    (ClassLine L l ∧ rep l ≠ 0) ∧ SameClass L (rep c) (rep l) := by
  rcases Finset.mem_insert.mp hl with rfl | hl
  · obtain ⟨h₁,h₂,_⟩ := mem_center.mp hc
    exact ⟨⟨h₁,h₂⟩,SameClass.refl _⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := mem_long.mp hl
  refine ⟨⟨h₁,?_⟩,h₂⟩
  intro he
  rw [dev,δ,he,q_zero] at h₃
  linarith

theorem cluster_disjoint (hm : MinSq (L : Set V) 4) (hg : 0 < g) :
    (centers L).toSet.PairwiseDisjoint (cluster L g) := by
  intro c hc d hd hn
  exact Finset.disjoint_left.mpr fun l hl hk =>
    hn (center_unique hm hc hd ((in_cluster hg hc hl).2.trans (in_cluster hg hd hk).2.symm))

theorem cluster_cover (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g)
    (hv : v ∈ L) (hv₀ : v ≠ 0) (hq : q v < 8 + 5*g) :
    pair v ∈ (centers L).biUnion (cluster L g) := by
  apply Finset.mem_biUnion.mpr
  rcases hgap _ hv with hneg | hpos
  · exact ⟨_,center_of_short hv hv₀ (by linarith),Finset.mem_insert_self _ _⟩
  obtain ⟨u,hu,he,ht⟩ := parity_representative hc hv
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

theorem cluster_sum (hg : 0 < g) (hc : c ∈ centers L) (a : Coeff) :
    ∑ l ∈ cluster L g c, a.radial g (q (rep l)) = cost L g a c := by
  obtain ⟨_,hn,hd⟩ := mem_center.mp hc
  have hnot : c ∉ longs L g 5 c := by
    intro h
    linarith [(mem_long.mp h).2.2.1]
  rw [cluster, Finset.sum_insert hnot, cost]
  apply congrArg₂ (· + ·)
  · unfold dev δ at hd
    rw [Coeff.radial,if_neg (q_pos hn).ne',if_pos (by linarith : q (rep c) < 8)]
    simp only [depth,dev,δ,neg_sub]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨_,_,h₁,h₂⟩ := mem_long.mp hl
    unfold dev δ at h₁ h₂
    have hq : 8 < q (rep l) := by linarith
    rw [Coeff.radial,if_neg (by linarith : q (rep l) ≠ 0),
      if_neg (not_lt.mpr hq.le),if_pos (by linarith : q (rep l) < 8 + 5*g)]
    rfl

theorem equation8 (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hg : 0 < g) (hg' : g ≤ 0.08)
    (hgap : Gap L g) {a : Coeff} (ha : a.Valid) :
    ∃ b : ℝ, 0 ≤ b ∧ HasSum (fun v : L => a.radial g (q v.val)) b := by
  let s := (centers L).biUnion (cluster L g)
  have hs (l) (hl : l ∈ s) : ClassLine L l ∧ rep l ≠ 0 := by
    obtain ⟨c,h₁,h₂⟩ := Finset.mem_biUnion.mp hl
    exact (in_cluster hg h₁ h₂).1
  have hf (v) (hv : v ∈ L) (hn : pair v ∉ s) : a.radial g (q v) = 0 := by
    by_cases h₀ : v = 0
    · simp [h₀,Coeff.radial]
    have hle : ¬ q v < 8+5*g := fun h => hn (cluster_cover hm hc hg hg' hgap hv h₀ h)
    rw [Coeff.radial,if_neg (q_pos h₀).ne',if_neg (by linarith : ¬ q v < 8),if_neg hle]
  refine ⟨_,?_,radial_labels s (a.radial g) hs hf⟩
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  unfold s
  rw [Finset.sum_biUnion (cluster_disjoint hm hg)]
  rw [Finset.sum_congr rfl (fun c h => cluster_sum hg h a)]
  exact total_cost hd hm hc hg hg' hgap ha


end
end Leech24.Switch
