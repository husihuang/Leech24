import Leech24.OpenHull
import Leech24.TransverseBasis

/-!
# Short rays from a vertex and from the midpoint of an edge
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open Filter Dirichlet
open scoped Topology

theorem near_vertex {F : VertexMap} (hf : atVertex w i F) (hx : x ∈ wedge F) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, w i + t • x ∈ inside w := by
  obtain ⟨⟨y,hy,rfl⟩,_⟩ := hx
  rw [in_chart hf]
  have hs : ∀ᶠ t : ℝ in 𝓝 0, t * (∑ k, y k) < 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  refine ⟨t • F y,⟨t • y,⟨fun k => mul_pos hp (hy k),?_⟩,map_smul _ _ _⟩,rfl⟩
  simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] using ht

theorem drop_surj (d : Space) : Function.Surjective (dropEdge d) := by
  intro u
  let v : Space := WithLp.toLp 2 (Fin.cons 0 u.ofLp)
  refine ⟨(turn d).symm v,?_⟩
  ext i
  rw [drop_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem near_edge (hw : AffineIndependent ℝ w) (h : i ≠ j)
    (hx : dropEdge (w j-w i) x ∈ wedge (edgeMap hw i j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, w i + ((1/2:ℝ) • (w j-w i) + t • x) ∈ inside w := by
  rw [edgeMap,dif_pos h] at hx
  obtain ⟨⟨y,hy,he⟩,_⟩ := hx
  let e := eIndex h
  let a := ∑ k, y k • (w (e k)-w i)
  have ha : dropEdge (w j-w i) (x-a) = 0 := by
    rw [map_sub,← he,eMap_apply,sub_eq_zero]
    simp only [a,map_sum,map_smul]; rfl
  obtain ⟨b,hb⟩ := drop_kernel (sub_ne_zero.mpr (hw.injective.ne h.symm)) ha
  have hs : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1/2 + t*b ∧ 1/2 + t*b + t*(∑ k, y k) < 1 := by
    have hc : Continuous (fun t : ℝ => 1/2 + t*b) := by fun_prop
    have hd : Continuous (fun t : ℝ => 1/2 + t*b + t*(∑ k, y k)) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by norm_num))).and
      (hd.continuousAt.eventually (gt_mem_nhds (by norm_num)))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  let z : Fin 24 → ℝ := Fin.cons (1/2 + t*b) (fun k => t*y k)
  have hz : z ∈ simplex (Fin 24) := by
    constructor
    · intro k
      cases k using Fin.cases
      · exact ht.1
      · exact mul_pos hp (hy _)
    · rw [Fin.sum_univ_succ]
      simpa only [z,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum] using ht.2
  rw [in_chart (vMap_at hw (edgeFirst h e))]
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  rw [full_apply]
  simp only [z,Fin.cons_zero,Fin.cons_succ,mul_smul,← Finset.smul_sum]
  rw [sub_eq_iff_eq_add.mp hb]
  unfold a
  module

end
end Leech24.Tiling
