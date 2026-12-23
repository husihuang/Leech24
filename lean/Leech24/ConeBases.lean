import Leech24.EdgeMeasure

/-!
# Bases indexed by the vertices opposite a vertex and an edge
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def synth (b : Fin n → E) : (Fin n → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ k, x k • b k
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

def basisOf (b : Fin n → E) (h : LinearIndependent ℝ b) (hd : finrank ℝ E = n) :
    (Fin n → ℝ) ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveOfFinrankEq (synth b)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx =>
      funext (Fintype.linearIndependent_iff.mp h x hx))) (by simp [hd])

def vIndex (i : Node) : Fin 24 ≃ others i :=
  Fintype.equivOfCardEq (by simp)

def eIndex (h : i ≠ j) : Fin 23 ≃ rest i j :=
  Fintype.equivOfCardEq (by simp [rest_card h])

theorem ind_at (hw : AffineIndependent ℝ w) {l : Fin n → Node} (hl : Function.Injective l)
    (hi : ∀ k, l k ≠ i) : LinearIndependent ℝ (fun k => w (l k)-w i) := by
  exact ((affineIndependent_iff_linearIndependent_vsub ℝ w i).mp hw).comp
    (fun k => (⟨l k,hi k⟩ : {x // x ≠ i})) (fun _ _ h => hl (congrArg Subtype.val h))

theorem ind_vertex (hw : AffineIndependent ℝ w) (e : Fin 24 ≃ others i) :
    LinearIndependent ℝ (fun k => w (e k)-w i) :=
  ind_at hw (Subtype.val_injective.comp e.injective) (fun k => mem_others.mp (e k).property)

def vMap (hw : AffineIndependent ℝ w) (e : Fin 24 ≃ others i) : VertexMap :=
  basisOf _ (ind_vertex hw e) (by simp [Space,Ax])

theorem vMap_apply (hw : AffineIndependent ℝ w) (e : Fin 24 ≃ others i) (x) :
    vMap hw e x = ∑ k, x k • (w (e k)-w i) := rfl

theorem vMap_at (hw : AffineIndependent ℝ w) (e : Fin 24 ≃ others i) : atVertex w i (vMap hw e) :=
  ⟨e,vMap_apply hw e⟩

end
end Leech24.Tiling
