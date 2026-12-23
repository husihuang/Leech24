import Leech24.ConeRatios
import Leech24.IntegralGrid

/-!
# Vertex expectations of an actual simplex
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

abbrev VertexMap := (Fin 24 → ℝ) ≃ₗ[ℝ] Space

def atVertex (w : Node → Space) (i : Node) (F : VertexMap) :=
  ∃ e : Fin 24 ≃ others i, ∀ x, F x = ∑ k, x k • (w (e k)-w i)

def vWeight (v : ℝ) (F : VertexMap) := volume.real (wedge F) / (v * regularV)

theorem vertex_cones (P : Diagram) {F : Node → VertexMap} {v : ℝ} (hv : 0 < v)
    (hf : ∀ i, atVertex w i (F i)) (hvol : ∀ i, volume.real (F i '' simplex (Fin 24)) = v) :
    P.vertexCone w (refLaw (Fin 24) 12 (1/2)) cV (fun i => vWeight v (F i)) := by
  intro i
  obtain ⟨e,he⟩ := hf i
  obtain ⟨a,b,M,hn,ht,hu,hd⟩ := v_suitable.route e
  let d := fun k => P.vScale i (e k)
  have hp : ∀ k, 0 < d k := fun k => P.vScale_pos (mem_others.mp (e k).property).symm
  let G := (Dirichlet.scale d hp).trans (F i)
  have hx (t) : linearSample M (P.vRay w i) t = G (u t) := by
    unfold linearSample
    rw [reindex e,hu]
    change _ = F i (Dirichlet.scale d hp (u t))
    rw [he]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [routed_eq,Diagram.vRay,smul_smul,mul_comm]
    rfl
  refine ⟨div_pos (wedge_pos _) (mul_pos hv regularV_pos),a,b,M,hn,ht.trans v_tr,?_,?_⟩
  · filter_upwards [ref_sector (Fin 24) 12 (1/2)] with t ht'
    rw [hx]
    exact q_pos ((map_ne_zero_iff G G.injective).mpr (coord_nonzero ht'))
  · have h := v_formula G
    rw [scaled_wedge,scaled_image,hvol] at h
    simp_rw [hx,hd]
    rw [vWeight,h,Diagram.vProd,reprod e]
    have hz := regularV_pos
    change _ = (∏ k, d k) * _
    field_simp

end
end Leech24.Tiling
