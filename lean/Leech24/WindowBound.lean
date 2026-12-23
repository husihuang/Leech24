import Leech24.WindowRank
import Leech24.Weight

/-!
# Closed windows in one parity class

A nonempty window of radius at most two contains the whole support
of the parity weight in its class. In particular this argument also
treats ties at the boundary of a window, including the window of radius zero.
-/
namespace Leech24.Window
noncomputable section
open Module
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {v x w : V} {u : ℝ}

theorem support_in_window (hm : MinSq (L : Set V) 4) (hx : x ∈ paritySet L v)
    (hw : w ∈ paritySet L v) (hxu : |q x - 8| ≤ u) (hwq : q w ≤ 8) :
    |q w - 8| ≤ u := by
  by_cases he : x = w
  · exact he ▸ hxu
  by_cases hn : x = -w
  · rwa [hn, q_neg] at hxu
  have hlim := parity_bound hm hw.1 (hx.2.symm.trans hw.2) he hn
  obtain ⟨hl, hh⟩ := abs_le.mp hxu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem window_weight (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hv : v ∈ L) (hu : u ≤ 2)
    (s : Finset V) (hs : ∀ y, y ∈ s ↔ y ∈ paritySet L v ∧ |q y - 8| ≤ u)
    (hn : s.Nonempty) : ∑ y ∈ s, weight (q y) = 2 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨hxv, hxu⟩ := (hs x).mp hx
  have hx0 : x ≠ 0 := by
    intro he
    have hl := hxu.trans hu
    rw [he, q_zero] at hl
    norm_num at hl
  have hnz : ¬ SameClass L v 0 := fun he =>
    absurd (zero_class_bound hm (hxv.2.symm.trans he) hx0)
      (by linarith [(abs_le.mp hxu).2])
  let g : ↥s → paritySet L v := fun y => ⟨y.val, ((hs _).mp y.property).1⟩
  have hi : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun a : paritySet L v => a.val) h)
  have ht := class_sum hd hm hc hv hnz
  have hz (y : paritySet L v) (hy : y ∉ Set.range g) : weight (q y.val) = 0 := by
    have hq : 8 < q y.val := by
      by_contra! hle
      exact hy ⟨⟨y.val, (hs _).mpr ⟨y.property,
        support_in_window hm hxv y.property hxu hle⟩⟩, rfl⟩
    simp [weight, not_lt.mpr hq.le, hq.ne']
  have hf : HasSum (fun y : ↥s => weight (q y.val)) 2 := (hi.hasSum_iff hz).mpr ht
  have hh := (hasSum_fintype _).unique hf
  rw [Finset.sum_subtype s (p := fun y => y ∈ s) (fun _ => Iff.rfl)]
  exact hh

def diff (a : ℝ) := h (dev a) - 24 * weight a

theorem window_sum (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hv : v ∈ L) (hu : u ≤ 2)
    (s : Finset V) (hs : ∀ y, y ∈ s ↔ y ∈ paritySet L v ∧ |q y - 8| ≤ u) :
    ∑ y ∈ s, diff (q y) ≤ 0 := by
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he]
  have hS : (s : Set V) ⊆ paritySet L v := fun _ hy => ((hs _).mp hy).1
  have hr (x) (hx : x ∈ (s : Set V)) := ((hs _).mp hx).2.trans hu
  have hneg (x) (hx : x ∈ (s : Set V)) : -x ∈ (s : Set V) := by
    obtain ⟨h1, h2⟩ := (hs _).mp hx
    exact (hs _).mpr ⟨⟨L.neg_mem h1.1, h1.2.neg h1.1⟩, by rwa [q_neg]⟩
  have hh := vector_sum hd hm hS hr hneg
  have hh' : ∑ x ∈ s, h (dev (q x)) ≤ 48 := by
    rw [Finset.sum_subtype s (p := fun y => y ∈ (s : Set V)) (fun _ => Iff.rfl)]
    exact hh
  unfold diff
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, window_weight hd hm hc hv hu s hs hn]
  linarith

end
end Leech24.Window
