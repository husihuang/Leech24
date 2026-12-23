import Leech24.HighWindow

/-!
# A single set of bounds for both parity regimes
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {L : Submodule ℤ Space} {ρ : ℝ}

/-- The common information needed from the two geometric constructions. -/
structure Bounds (f : Ax → Space) (t : Ax → ℝ) (s : ℝ) : Prop where
  pos : 0 ≤ s
  small : s ≤ 1/100
  traceH : Frame.traceH (synth f) = tr t
  trace_pos : 0 ≤ tr t
  trace_global : tr t < 735/1000
  spread : q (traceFree (synth f)) ≤ 546/1000
  window : MetricWindow (synth f)
  index_bounds : ∀ {L : Submodule ℤ Space} {ρ : ℝ}, DensityData L ρ →
    Switch.Gap L (8*s) →
    6144 < 8192*ρ*|LinearMap.det (synth f)| ∧ 8192*ρ*|LinearMap.det (synth f)| < 10240
  cap_11 : 8*s ≤ 11/1000 →
    tr t < 326/1000 ∧ frobSq (synth f) ≤ 119/1000
  cap_19 : 8*s ≤ 19/1000 →
    tr t < 415/1000 ∧ frobSq (synth f) ≤ 179/1000
  cap_30 : 8*s ≤ 30/1000 →
    tr t < 504/1000 ∧ frobSq (synth f) ≤ 264/1000
  cap_42 : 8*s ≤ 42/1000 →
    tr t < 578/1000 ∧ frobSq (synth f) ≤ 347/1000
  cap_45 : 8*s ≤ 45/1000 →
    tr t < 594/1000 ∧ frobSq (synth f) ≤ 368/1000
  cap_56 : 8*s ≤ 56/1000 →
    tr t < 646/1000 ∧ frobSq (synth f) ≤ 433/1000
  cap_58 : 8*s ≤ 58/1000 →
    tr t < 655/1000 ∧ frobSq (synth f) ≤ 446/1000
  cap_80 : 8*s ≤ 80/1000 →
    tr t < 735/1000 ∧ frobSq (synth f) ≤ 562/1000
  cap_30_coarse : 8*s ≤ 30/1000 →
    tr t < 504/1000 ∧ frobSq (synth f) ≤ 265/1000

theorem Prepared.bounds (a : Prepared f t s) : Bounds f t s :=
  ⟨a.pos,a.small,a.traceH,a.trace_pos,a.trace_global,a.spread,a.window,
   fun h hg => a.index_bounds h hg,
   a.cap_11,
   a.cap_19,
   a.cap_30,
   a.cap_42,
   a.cap_45,
   a.cap_56,
   a.cap_58,
   a.cap_80,
   a.cap_30_coarse⟩

theorem Balanced.bounds (a : Balanced f t) : Bounds f t 0 := by
  refine ⟨le_rfl,by norm_num,a.traceH,a.trace_pos,by linarith only [a.trace_bound],
    a.spread,a.window,fun h _ => a.index_bounds h,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    intro _ <;> constructor <;> linarith only [a.trace_bound,a.frob]

theorem Bounds.inj (a : Bounds f t s) : Function.Injective (synth f) := by
  intro x y he
  by_contra hn
  have hh := a.window.spectral (x-y)
  rw [map_sub,he,sub_self,q_zero] at hh
  exact (not_lt.mpr hh) (mul_pos (by norm_num) (q_pos (sub_ne_zero.mpr hn)))

def Bounds.map (a : Bounds f t s) : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInjectiveEndo (synth f) a.inj).toContinuousLinearEquiv

theorem Bounds.map_apply (a : Bounds f t s) (x : Space) :
    a.map x = synth f x := rfl

theorem Bounds.exact_grid (a : Bounds f t s) (h : Sourced L f)
    (hm : MinSq (L : Set Space) 4) : ExactGrid (preimage L a.map) := by
  let N := preimage L a.map
  have he : Represents N a.map L := preimage_iff _ _
  have hh (z : ZVec) (hz : 2 ∣ tot z) : iv z ∈ N :=
    (he _).mpr (sourced_even h z hz)
  intro z
  refine ⟨?_,hh z⟩
  intro hz
  by_contra hn
  have hv : iv (z-unitZ 0) ∈ N := by
    apply hh
    rw [map_sub,show tot (unitZ 0) = 1 by simp [unitZ,tot_eq,Pi.single_apply]]
    omega
  rw [map_sub] at hv
  have hb : basisVec 0 ∈ N := (N.sub_mem_iff_right hz).mp hv
  have hnz : basisVec 0 ≠ 0 := by
    intro h0
    have hh := basis_at 0 0
    rw [h0] at hh; simp at hh
  have hx : 2 ≤ q (synth f (basisVec 0)) := he.large hm _ hb hnz
  have hu := a.window.upper 0
  rw [devDiag] at hu
  linarith only [hu,hx]

end
end Leech24.Extraction.Flexible
