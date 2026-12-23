import Leech24.SupportingBall
import Mathlib.Analysis.Convex.Topology

/-!
# The supporting contact hull contains the specified point
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Set Metric Filter
open scoped Topology
variable {L : Submodule ℤ Space} {x c z v : Space} {t : ℝ}

variable [DiscreteTopology L]

theorem sites_finite (L : Submodule ℤ Space) [DiscreteTopology L] (c : Space) (r : ℝ) :
    {z ∈ L | q (c-z) ≤ r}.Finite := by
  refine (finite_balls L (2*(q c+r))).subset ?_
  rintro z ⟨hz,hq⟩
  have hh := q_parallelogram c (c-z)
  rw [sub_sub_cancel] at hh
  exact ⟨hz,by linarith only [hh,hq,q_nonneg (c+(c-z))]⟩

theorem closest (hc : CoversSq (L : Set Space) 2) (y : Space) :
    ∃ z ∈ L, q (y-z) ≤ 2 ∧ ∀ w ∈ L, q (y-z) ≤ q (y-w) := by
  obtain ⟨a,ha,he⟩ := hc y
  let s := (sites_finite L y 2).toFinset
  have hs (w) : w ∈ s ↔ w ∈ L ∧ q (y-w) ≤ 2 := Finite.mem_toFinset _
  obtain ⟨z,hz,hm⟩ := s.exists_min_image (fun w => q (y-w)) ⟨a,(hs _).mpr ⟨ha,he⟩⟩
  obtain ⟨hl,hq⟩ := (hs _).mp hz
  refine ⟨z,hl,hq,fun w hw => ?_⟩
  rcases le_total (q (y-w)) 2 with h|h
  · exact hm w ((hs _).mpr ⟨hw,h⟩)
  · exact hq.trans h

namespace Support
variable (S : Support L x) (hc : CoversSq (L : Set Space) 2)

def r2 := S.level + q (S.center-x)
def contact := {z ∈ L | q (S.center-z) = S.r2}

theorem finite : S.contact.Finite :=
  (sites_finite L S.center S.r2).subset fun _ h => ⟨h.1,h.2.le⟩

omit [DiscreteTopology L] in
theorem tight (a : Space) (h : ∀ w ∈ L, q (c-a) ≤ q (c-w)) :
    q (c-a) ≤ S.level + q (c-x) := by
  have he := S.max c (q (c-a) - q (c-x)) (fun w hw => by
    rw [sub_add_cancel]; exact h w hw)
  linarith

theorem stable (v : Space) : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ L, q (S.center+t • v-z) ≤ 2 →
    q (S.center+t • v-z) ≤ S.level + q (S.center+t • v-x) → z ∈ S.contact := by
  let W := {z ∈ L | q (S.center-z) ≤ 6}
  have hw : W.Finite := sites_finite L _ _
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ W,
      q (S.center+t • v-z) ≤ S.level + q (S.center+t • v-x) → z ∈ S.contact := by
    apply hw.eventually_all.mpr
    intro z hz
    rcases (S.le z hz.1).eq_or_lt with h|h
    · exact Eventually.of_forall fun _ _ => ⟨hz.1,h.symm⟩
    have hg (a : Space) : Continuous (fun t : ℝ => q (S.center+t • v-a)) :=
      continuous_q.comp ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const)
    have hh : S.level + q (S.center+(0:ℝ) • v-x) < q (S.center+(0:ℝ) • v-z) := by simpa using h
    have hh' := (continuous_const.add (hg x)).continuousAt.eventually_lt (hg z).continuousAt hh
    exact hh'.mono fun _ ht hl => False.elim (not_le.mpr ht hl)
  have hq : ∀ᶠ t : ℝ in 𝓝 0, q (t • v) < 1 :=
    (continuous_q.comp (continuous_id.smul continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [he,hq] with t ht hs
  intro z hz hd
  apply ht z
  have hh := q_parallelogram (S.center+t • v-z) (t • v)
  rw [show S.center+t • v-z-t • v = S.center-z by abel] at hh
  exact ⟨hz,by linarith only [hh,hs,hd,q_nonneg (S.center+t • v-z+t • v)]⟩

include hc in
theorem direction (v : Space) : ∃ z ∈ S.contact, 0 ≤ ⟪v,z-x⟫ := by
  have he := (S.stable v).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have hp : 0 < t := ht'
  obtain ⟨z,hz,hd,hm⟩ := closest hc (S.center+t • v)
  have hu := S.tight z hm
  have ha := ht z hz hd hu
  have hb : q (S.center-z) = S.level + q (S.center-x) := ha.2
  rw [add_sub_right_comm,add_sub_right_comm S.center (t • v) x,
    q_add,q_add,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm v (S.center-z),real_inner_comm v (S.center-x),inner_sub_right,inner_sub_right] at hu
  refine ⟨z,ha,?_⟩
  rw [inner_sub_right]
  apply nonneg_of_mul_nonneg_left _ hp
  linarith only [hu,hb]

include hc in
theorem hull : x ∈ convexHull ℝ S.contact := by
  obtain ⟨z,hz,_⟩ := S.direction hc 0
  have hn : (convexHull ℝ S.contact).Nonempty := ⟨z,subset_convexHull ℝ _ hz⟩
  have hk := convex_convexHull ℝ S.contact
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex hn
    S.finite.isCompact_convexHull.isClosed.isComplete hk x
  obtain ⟨a,ha,hd⟩ := S.direction hc (x-y)
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hk hy).mp he a (subset_convexHull ℝ _ ha)
  by_contra hx
  have hp := q_pos (sub_ne_zero.mpr (show x ≠ y from fun h => hx (h.symm ▸ hy)))
  rw [show a-y = (a-x)+(x-y) by abel,inner_add_right,real_inner_self_eq_norm_sq] at hh
  unfold q at hp
  linarith

end Support

end
end Leech24.Tiling
