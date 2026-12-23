import Leech24.ReferenceTrace
import Leech24.Exchangeable

/-!
# Routing the exchangeable reference moments to faces of a simplex
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {v : Surface ι} {p b : ℚ} {r c : ℝ}

open Angle
variable {s : Finset Node}

def routed (e : ι ≃ s) (v : Surface ι) (j : Node) :=
  if h : j ∈ s then u v (e.symm ⟨j,h⟩) else 0

omit [Nonempty ι] in
theorem routed_eq (e : ι ≃ s) (v : Surface ι) (i : ι) :
    routed e v (e i) = u v i := by simp [routed,(e i).property]

omit [Nonempty ι] in
theorem reindex {V : Type*} [AddCommMonoid V] (e : ι ≃ s) (g : Node → V) :
    ∑ j ∈ s, g j = ∑ i, g (e i) := by
  rw [← Finset.sum_attach s g]
  exact (e.sum_comp (fun i => g i.val)).symm

theorem Suitable.route [Nontrivial ι] (h : Suitable ι p b c r) (e : ι ≃ s) :
    ∃ a d : ℝ, ∃ M : Moments (refLaw ι p b) s a d, M.Normalized c r ∧
      M.trace = trace ι p b c r ∧ M.u = routed e ∧ M.den = den c r := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let a := ∫ v, entry c r i i v ∂refLaw ι p b
  let d := ∫ v, entry c r i j v ∂refLaw ι p b
  have hi (k) (hk : k ∈ s) (l) (hl : l ∈ s) :
      Integrable (fun v => routed e v k * routed e v l / den c r v) (refLaw ι p b) := by
    simp only [routed,dif_pos hk,dif_pos hl]
    exact h.entry_int _ _
  have hv (k) (hk : k ∈ s) (l) (hl : l ∈ s) :
      ∫ v, routed e v k * routed e v l / den c r v ∂refLaw ι p b = if k = l then a else d := by
    simp only [routed,dif_pos hk,dif_pos hl]
    split
    next ht => subst l; exact h.diagonal _ _
    next ht =>
      have he : e.symm ⟨k,hk⟩ ≠ e.symm ⟨l,hl⟩ :=
        fun f => ht (congrArg Subtype.val (e.symm.injective f))
      exact h.distinct he hij
  let M : Moments (refLaw ι p b) s a d := ⟨routed e,den c r,hi,hv⟩
  have hs v : ∑ k ∈ s, M.u v k ^ 2 = statistic v := by
    change ∑ k ∈ s, routed e v k ^ 2 = _
    rw [reindex e]
    simp only [routed_eq]; rfl
  refine ⟨a,d,M,?_,?_,rfl,rfl⟩
  · filter_upwards [ref_sector ι p b] with v hv
    refine ⟨h.den_pos hv,?_,?_⟩
    · change ∑ k ∈ s, routed e v k = 1
      rw [reindex e]
      simp only [routed_eq]; exact sum_coords hv
    · rw [hs]
      exact mul_div_cancel₀ _ h.hc.ne'
  · simp_rw [Moments.trace,hs]
    exact h.trace_integral

end
end Leech24.Dirichlet
