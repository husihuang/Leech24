import Leech24.ConeBases

/-!
# The open simplex in any of its vertex charts
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

def inside (w : Node → Space) : Set Space :=
  {x | ∃ y : Nodes, (∀ k, 0 < y k) ∧ (∑ k, y k) = 1 ∧ (∑ k, y k • w k) = x}

theorem sum_node {E : Type*} [AddCommMonoid E] (e : Fin 24 ≃ others i) (f : Node → E) :
    ∑ k, f k = f i + ∑ k, f (e k) := by
  rw [← reindex e,others,Finset.add_sum_erase _ _ (Finset.mem_univ i)]

theorem center_sum (w : Node → Space) (i : Node) (y : Nodes) (hy : ∑ k, y k = 1) :
    ∑ k, y k • w k = w i + ∑ k, y k • (w k-w i) := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hy,one_smul]
  abel

theorem in_chart {F : VertexMap} (hf : atVertex w i F) :
    inside w = (w i + ·) '' (F '' simplex (Fin 24)) := by
  obtain ⟨e,he⟩ := hf
  ext x
  constructor
  · rintro ⟨y,hp,hs,rfl⟩
    let z := fun k => y (e k)
    refine ⟨F z,⟨z,⟨fun k => hp (e k),?_⟩,rfl⟩,?_⟩
    · change ∑ k, y (e k) < 1
      rw [sum_node e] at hs
      linarith [hp i]
    · rw [center_sum w i _ hs,sum_node e,he,sub_self,smul_zero,zero_add]
  · rintro ⟨v,⟨z,hz,rfl⟩,rfl⟩
    let y : Nodes := fun l => if hl : l ∈ others i then z (e.symm ⟨l,hl⟩) else 1 - ∑ k, z k
    have hy (k) : y (e k) = z k := by
      simp only [y,dif_pos (e k).property]
      exact congrArg z (e.symm_apply_apply k)
    have hs : ∑ k, y k = 1 := by
      rw [sum_node e]
      simp only [hy,show y i = 1 - ∑ k, z k by simp [y]]
      ring
    refine ⟨y,fun k => ?_,hs,?_⟩
    · dsimp [y]
      split
      · exact hz.1 _
      · exact sub_pos.mpr hz.2
    · rw [center_sum w i _ hs,sum_node e,he,sub_self,smul_zero,zero_add]
      simp only [hy]

theorem open_inside (hw : AffineIndependent ℝ w) : IsOpen (inside w) := by
  rw [in_chart (vMap_at hw (vIndex 0))]
  exact (isOpenMap_add_left _) _
    ((vMap hw (vIndex 0)).toContinuousLinearEquiv.toHomeomorph.isOpenMap _ (open_simplex _))

theorem translate_vol (c : Space) (s : Set Space) :
    volume.real ((c + ·) '' s) = volume.real s := by
  rw [measureReal_def,measureReal_def,← measure_preimage_add volume c ((c + ·) '' s),
    preimage_image_eq _ (show Function.Injective (c + ·) from fun _ _ h => add_left_cancel h)]

theorem vol_chart {F : VertexMap} (hf : atVertex w i F) :
    volume.real (F '' simplex (Fin 24)) = volume.real (inside w) := by
  rw [in_chart hf,translate_vol]

theorem inside_pos (hw : AffineIndependent ℝ w) : 0 < volume.real (inside w) := by
  rw [← vol_chart (vMap_at hw (vIndex 0)),simplex_image]
  exact div_pos (jac_pos _) (by positivity)

end
end Leech24.Tiling
