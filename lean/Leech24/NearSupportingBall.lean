import Leech24.IntegralGrid
import Leech24.Voronoi

/-!
# Relaxed covering bound. An empty sphere supporting the lower envelope above an arbitrary point
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Set Metric Filter
open scoped Topology
variable {L : Submodule ℤ Space} {x c z v : Space} {t : ℝ}

def supportsAt (L : Submodule ℤ Space) (x c : Space) (t : ℝ) :=
  ∀ z ∈ L, t + q (c-x) ≤ q (c-z)

def tangent (L : Submodule ℤ Space) (x : Space) :=
  {a : Space × ℝ | 0 ≤ a.2 ∧ supportsAt L x a.1 a.2}

theorem tangent_closed (L : Submodule ℤ Space) (x : Space) :
    IsClosed (tangent L x) := by
  unfold tangent supportsAt
  simp only [setOf_and,setOf_forall]
  refine (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun z =>
    isClosed_iInter fun _ => ?_)
  exact isClosed_le (continuous_snd.add (continuous_q.comp (continuous_fst.sub continuous_const)))
    (continuous_q.comp (continuous_fst.sub continuous_const))

theorem supportsAt.bound (h : supportsAt L x c t) (hc : CoversSq (L : Set Space) 2.000001) :
    t + q (c-x) ≤ 2.000001 := by
  obtain ⟨z,hz,he⟩ := hc c
  exact (h z hz).trans he

theorem tangent_compact (hc : CoversSq (L : Set Space) 2.000001) (x : Space) :
    IsCompact (tangent L x) := by
  refine ((isCompact_closedBall x (Real.sqrt 2.000001)).prod (isCompact_Icc (a := (0:ℝ)) (b := 2.000001))).of_isClosed_subset (tangent_closed L x) ?_
  rintro ⟨c,t⟩ ⟨(ht : 0 ≤ t),(hs : supportsAt L x c t)⟩
  have h := hs.bound hc
  refine ⟨show c ∈ closedBall x (Real.sqrt 2.000001) from ?_,ht,show t ≤ 2.000001 from ?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (show q (c-x) ≤ 2.000001 by linarith)
  · linarith [q_nonneg (c-x)]

structure Support (L : Submodule ℤ Space) (x : Space) where
  center : Space
  level : ℝ
  pos : 0 ≤ level
  le : supportsAt L x center level
  max : ∀ y t, supportsAt L x y t → t ≤ level

theorem supports (hc : CoversSq (L : Set Space) 2.000001) (x : Space) :
    Nonempty (Support L x) := by
  have hn : (x,0) ∈ tangent L x :=
    ⟨le_rfl,fun z _ => by simp only [sub_self,q_zero,zero_add]; exact q_nonneg _⟩
  obtain ⟨⟨c,t⟩,⟨ht,hs⟩,hm⟩ := (tangent_compact hc x).exists_isMaxOn ⟨_,hn⟩ continuous_snd.continuousOn
  refine ⟨c,t,ht,hs,fun y u hu => ?_⟩
  rcases le_total u 0 with hn|hp
  · exact hn.trans ht
  · exact hm (show (y,u) ∈ tangent L x from ⟨hp,hu⟩)

end
end Leech24.Tiling.Near
