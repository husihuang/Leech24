import Leech24.Switching
import Leech24.WindowRank

/-!
# A common set of labels for the switching count

All sums and all fibers below use the same label for v and −v,
regardless of the family or cutoff from which v was selected.
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

def rep (l : Set V) : V :=
  if h : ∃ w, pair w = l then h.choose else 0

def dev (l : Set V) : ℝ := δ (rep l)

omit [InnerProductSpace ℝ V] in
theorem rep_pair (v : V) : pair (rep (pair v)) = pair v := by
  have h : ∃ w, pair w = pair v := ⟨v,rfl⟩
  rw [rep, dif_pos h]
  exact h.choose_spec

omit [InnerProductSpace ℝ V] in
@[simp] theorem dev_pair (v : V) : dev (pair v) = δ v := Quad.delta_of_pair (rep_pair v)

omit [InnerProductSpace ℝ V] in
theorem rep_same (hv : v ∈ L) : SameClass L v (rep (pair v)) := by
  rcases pair_eq.mp (rep_pair v) with h | h
  · rw [h]
    exact SameClass.refl _
  · rw [h]
    exact (SameClass.refl v).neg hv

omit [InnerProductSpace ℝ V] in
theorem closed_mem (he : pair u = pair v) (hv : v ∈ L) : u ∈ L := by
  rcases pair_eq.mp he with rfl | rfl
  · exact hv
  · exact L.neg_mem hv

def ClassLine (L : Submodule ℤ V) (l : Set V) := pair (rep l) = l ∧ rep l ∈ L

omit [InnerProductSpace ℝ V] in
theorem class_pair (hv : v ∈ L) : ClassLine L (pair v) :=
  ⟨rep_pair v, closed_mem (rep_pair v) hv⟩

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

def smallLines (L : Submodule ℤ V) [DiscreteTopology L] (B : ℝ) :=
  (finite_balls L B).toFinset.image pair

def centers (L : Submodule ℤ V) [DiscreteTopology L] :=
  (smallLines L 8).filter fun l => rep l ≠ 0 ∧ dev l < 0

def longs (L : Submodule ℤ V) [DiscreteTopology L] (g r : ℝ) (c : Set V) :=
  (smallLines L (8+r*g)).filter fun l =>
    SameClass L (rep c) (rep l) ∧ g ≤ dev l ∧ dev l < r*g

theorem mem_small {B : ℝ} : l ∈ smallLines L B ↔ ClassLine L l ∧ q (rep l) ≤ B := by
  rw [smallLines, Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨h₁,h₂⟩ := Set.Finite.mem_toFinset _ |>.mp hv
    have he := dev_pair v
    unfold dev δ at he
    exact ⟨class_pair h₁, by linarith⟩
  · rintro ⟨⟨he,hv⟩,hq⟩
    exact ⟨_, (Set.Finite.mem_toFinset _).mpr ⟨hv,hq⟩, he⟩

theorem mem_center : c ∈ centers L ↔ ClassLine L c ∧ rep c ≠ 0 ∧ dev c < 0 := by
  rw [centers, Finset.mem_filter, mem_small]
  unfold dev δ
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by linarith [h.2.2]⟩,h.2⟩⟩

theorem center_of_short (hv : v ∈ L) (h₀ : v ≠ 0) (hδ : δ v < 0) :
    pair v ∈ centers L := by
  rw [mem_center, dev_pair]
  refine ⟨class_pair hv,?_,hδ⟩
  rcases pair_eq.mp (rep_pair v) with h | h <;> simp [h,h₀]

theorem center_unique {c' : Set V} (hm : MinSq (L : Set V) 4)
    (hc : c ∈ centers L) (hc' : c' ∈ centers L) (he : SameClass L (rep c) (rep c')) :
    c = c' := by
  obtain ⟨⟨ha,_⟩,_,h₁⟩ := mem_center.mp hc
  obtain ⟨⟨hb,hb'⟩,_,h₂⟩ := mem_center.mp hc'
  unfold dev δ at h₁ h₂
  exact ha.symm.trans ((pair_eq.mpr (short_unique hm hb' he (by linarith) (by linarith))).trans hb)

theorem mem_long : l ∈ longs L g r c ↔ ClassLine L l ∧
    SameClass L (rep c) (rep l) ∧ g ≤ dev l ∧ dev l < r*g := by
  rw [longs, Finset.mem_filter, mem_small]
  unfold dev δ
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by linarith [h.2.2.2]⟩,h.2⟩⟩

theorem long_of_pair (hv : v ∈ L) (hu : u ∈ L) (hs : SameClass L v u)
    (hδ : g ≤ δ u) (hq : δ u < r*g) : pair u ∈ longs L g r (pair v) := by
  rw [mem_long,dev_pair]
  exact ⟨class_pair hu,(rep_same hv).symm.trans (hs.trans (rep_same hu)),hδ,hq⟩

theorem long_bond (hg : 0 < g) (hc : c ∈ centers L) (hl : l ∈ longs L g r c) :
    Bond L (rep c) (rep l) := by
  obtain ⟨⟨_,hc'⟩,_,h₁⟩ := mem_center.mp hc
  obtain ⟨⟨_,hl'⟩,hs,h₂,_⟩ := mem_long.mp hl
  unfold dev at h₁ h₂
  exact ⟨hc',hl',hs,fun he => by linarith [Quad.delta_of_pair he]⟩

theorem long_lower (hm : MinSq (L : Set V) 4) (hg : 0 < g)
    (hc : c ∈ centers L) (hl : l ∈ longs L g r c) : -dev c ≤ dev l := by
  unfold dev
  linarith [(long_bond hg hc hl).sum_ge hm]

theorem longs_mono {t : ℝ} (hg : 0 < g) (h : r ≤ t) (c : Set V) :
    longs L g r c ⊆ longs L g t c := by
  intro l hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_long.mp hl
  exact mem_long.mpr ⟨h₁,h₂,h₃,h₄.trans_le (mul_le_mul_of_nonneg_right h hg.le)⟩


end
end Leech24.Switch
