import Leech24.FrameCaps
import Leech24.ExtractGrid

/-!
# The frame lemma and the full metric window needed in the classification
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {L : Submodule ℤ Space} {w : Space}

theorem Prepared.window (a : Prepared f t s) : MetricWindow (synth f) := by
  have hg := (a.cap_80 (by linarith only [a.small])).2
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [a.traceH]; linarith only [a.trace_global]
  · linarith only [a.spread]
  · linarith only [hg]
  · rw [a.budget_eq]; linarith only [a.trace_global,a.small]
  · intro i; rw [a.dev]; linarith only [a.width i,a.small]
  · intro i; rw [a.dev]; linarith only [a.tight i]
  intro x
  apply le_trans _ (a.spectral x)
  exact mul_le_mul_of_nonneg_right (by linarith only [a.small]) (q_nonneg _)

theorem Prepared.orthogonal (a : Prepared f t s) (h : s = 0) :
    ∀ x, q (a.map x) = q x := by
  have hh : tr t = 0 := le_antisymm (by simpa [h] using a.trace_max) a.trace_pos
  have hz := a.small_cost (by rw [hh]; norm_num)
  have he : err (synth f) = 0 := q_eq_zero.mp (le_antisymm
    (a.frob.trans (hz.trans (by rw [hh,mul_zero]))) (q_nonneg _))
  intro x
  have hx := moment_error (synth f) x
  rw [he,inner_zero_left,Frame.dev] at hx
  exact sub_eq_zero.mp hx.symm

structure Decomposition (L : Submodule ℤ Space) (s : ℝ) where
  f : Ax → Space
  t : Ax → ℝ
  data : Prepared f t s
  grid_eq : ExactGrid (preimage L data.map)

namespace Decomposition

variable (e : Decomposition L s)
def P := e.data.map
def N := preimage L e.P

theorem represents : Represents e.N e.P L := preimage_iff _ _
theorem exact_grid : ExactGrid e.N := e.grid_eq
theorem window : MetricWindow e.P.toLinearMap := e.data.window
theorem map_eq : e.P.toLinearMap = synth e.f := rfl

instance [DiscreteTopology L] : DiscreteTopology e.N := by
  unfold N preimage
  infer_instance

instance [DiscreteTopology L] [IsZLattice ℝ L] : IsZLattice ℝ e.N := by
  unfold N preimage
  infer_instance

end Decomposition

theorem frame_lemma [DiscreteTopology L] (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (hw : w ∈ L) (he : q w = 8*(1-s))
    (hs : 0 ≤ s) (hu : s ≤ 1/100) : Nonempty (Decomposition L s) := by
  obtain ⟨f,t,a,h⟩ := prepare hm hc hw he hs hu
  exact ⟨f,t,a,a.exact_grid h hm⟩

end
end Leech24.Extraction
