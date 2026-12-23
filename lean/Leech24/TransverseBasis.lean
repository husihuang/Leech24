import Leech24.ConeBases

/-!
# Full rank after projection along an edge
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

def edgeFirst (h : i ≠ j) (e : Fin 23 ≃ rest i j) : Fin 24 ≃ others i :=
  let l : Fin 24 → others i := Fin.cons ⟨j,mem_others.mpr h.symm⟩
    (fun k => ⟨(e k).val,mem_others.mpr (mem_rest.mp (e k).property).2⟩)
  Equiv.ofBijective l (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
    intro a b he
    have hh := congrArg Subtype.val he
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · rename_i k
      exact False.elim ((mem_rest.mp (e k).property).1 hh.symm)
    · rename_i k
      exact False.elim ((mem_rest.mp (e k).property).1 hh)
    · exact congrArg Fin.succ (e.injective (Subtype.ext hh)))

theorem full_apply (hw : AffineIndependent ℝ w) (h : i ≠ j) (e : Fin 23 ≃ rest i j)
    (x : Fin 24 → ℝ) :
    vMap hw (edgeFirst h e) x =
    x 0 • (w j-w i) + ∑ k, x k.succ • (w (e k)-w i) := by
  rw [vMap_apply,Fin.sum_univ_succ]; rfl

theorem ind_edge (hw : AffineIndependent ℝ w) (h : i ≠ j) (e : Fin 23 ≃ rest i j) :
    LinearIndependent ℝ (fun k => dropEdge (w j-w i) (w (e k)-w i)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro x hx k
  have hv : dropEdge (w j-w i) (∑ a, x a • (w (e a)-w i)) = 0 := by
    simp only [map_sum,map_smul,hx]
  obtain ⟨t,ht⟩ := drop_kernel (sub_ne_zero.mpr (hw.injective.ne h.symm)) hv
  let y : Fin 24 → ℝ := Fin.cons (-t) x
  have hy : vMap hw (edgeFirst h e) y = 0 := by
    rw [full_apply]
    simp only [y,Fin.cons_zero,Fin.cons_succ,ht,neg_smul,neg_add_cancel]
  have hz := (map_eq_zero_iff _ (vMap hw (edgeFirst h e)).injective).mp hy
  exact congrFun hz k.succ

def eMap (hw : AffineIndependent ℝ w) (h : i ≠ j) (e : Fin 23 ≃ rest i j) : EdgeMap :=
  basisOf _ (ind_edge hw h e) (by simp [Cross])

theorem eMap_apply (hw : AffineIndependent ℝ w) (h : i ≠ j) (e : Fin 23 ≃ rest i j) (x) :
    eMap hw h e x = ∑ k, x k • dropEdge (w j-w i) (w (e k)-w i) := rfl

theorem eMap_at (hw : AffineIndependent ℝ w) (h : i ≠ j) (e : Fin 23 ≃ rest i j) :
    atEdge w i j (eMap hw h e) := ⟨e,eMap_apply hw h e⟩

def edgeMap (hw : AffineIndependent ℝ w) (i j : Node) : EdgeMap :=
  if h : i ≠ j then eMap hw h (eIndex h)
  else (WithLp.linearEquiv 2 ℝ (Fin 23 → ℝ)).symm

end
end Leech24.Tiling
