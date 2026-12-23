import Leech24.NormalMap

/-!
# Projected expectations of an actual simplex
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

abbrev EdgeMap := (Fin 23 → ℝ) ≃ₗ[ℝ] Cross

def atEdge (w : Node → Space) (i j : Node) (G : EdgeMap) :=
  ∃ e : Fin 23 ≃ rest i j, ∀ x, G x =
    ∑ k, x k • dropEdge (w j-w i) (w (e k)-w i)

def eWeight (P : Diagram) (w : Node → Space) (v : ℝ) (G : Node → Node → EdgeMap)
    (i j : Node) :=
  P.F i j * volume.real (wedge (G i j)) * ‖w j-w i‖ / (24 * v * regularE)

theorem edge_cones (P : Diagram) {G : Node → Node → EdgeMap} {v : ℝ} (hv : 0 < v)
    (hw : Function.Injective w)
    (hg : ∀ i j, i ≠ j → atEdge w i j (G i j))
    (hvol : ∀ i j, i ≠ j → ‖w j-w i‖ * volume.real (G i j '' simplex (Fin 23)) = 24 * v) :
    P.edgeCone w (refLaw (Fin 23) (23/2) (2/3)) cE (eWeight P w v G) := by
  intro i j hij
  have hw' : w j-w i ≠ 0 := sub_ne_zero.mpr (hw.ne hij.symm)
  obtain ⟨e,he⟩ := hg i j hij
  obtain ⟨a,b,M,hn,ht,hu,hd⟩ := e_suitable.route e
  let d := fun k => P.eScale i j (e k)
  have hp : ∀ k, 0 < d k := fun k => P.eScale_pos hij _
  let H := (Dirichlet.scale d hp).trans (G i j)
  have hx (t) : q (perp (w j-w i) (linearSample M (P.eRay w i j) t)) = q (H (u t)) := by
    rw [drop_q hw',linearSample,reindex e,hu,map_sum]
    change _ = q (G i j (Dirichlet.scale d hp (u t)))
    rw [he]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [routed_eq,Diagram.eRay,map_smul,map_smul,drop_mid,smul_smul,mul_comm]
    rfl
  refine ⟨div_pos (mul_pos (mul_pos (P.F_pos i j) (wedge_pos _)) (norm_pos_iff.mpr hw'))
    (mul_pos (by positivity) regularE_pos),a,b,M,hn,ht.trans e_tr,?_,?_⟩
  · filter_upwards [ref_sector (Fin 23) (23/2) (2/3)] with t ht'
    rw [hx]
    exact q_pos ((map_ne_zero_iff H H.injective).mpr (coord_nonzero ht'))
  · have h := e_formula H
    rw [scaled_wedge,scaled_image] at h
    simp_rw [hx,hd]
    rw [eWeight,h,Diagram.eProd,reprod e]
    have hz := regularE_pos
    change _ = P.F i j * (∏ k, d k) * _
    rw [div_eq_iff (by positivity : (24:ℝ) * v * regularE ≠ 0),← hvol i j hij]
    ring

end
end Leech24.Tiling
