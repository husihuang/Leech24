import Leech24.WindowBound
import Leech24.LayerCake

/-!
# Radial window inequalities for all twenty indices

Replacing integration by the finite layer-cake lemma avoids measurability
issues. The formal weighting function agrees with the truncated formula
on the full real line, since its cutoff vanishes outside [6,10].
-/
namespace Leech24.Window
noncomputable section
open Module
open scoped Classical

def cutoff (i : ℕ) (a : ℝ) := min 1 (max 0 ((i : ℝ) - 10*|a-8|))

def W (i : ℕ) (a : ℝ) := cutoff i a * diff a

variable {i : ℕ} {a d : ℝ}

theorem cutoff_nonneg (i : ℕ) (a : ℝ) : 0 ≤ cutoff i a :=
  le_min zero_le_one (le_max_left _ _)

theorem superlevel (i : ℕ) (a : ℝ) (hd : 0 < d) :
    d ≤ cutoff i a ↔ d ≤ 1 ∧ |a-8| ≤ (i-d)/10 := by
  rw [cutoff, le_min_iff, le_max_iff, or_iff_right (not_le.mpr hd)]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem W_outside (hi : i ≤ 20) (ha : 2 ≤ |a-8|) : W i a = 0 := by
  have hib : (i : ℝ) ≤ 20 := by exact_mod_cast hi
  have hh : (i : ℝ) - 10*|a-8| ≤ 0 := by linarith
  simp [W, cutoff, max_eq_left hh]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] {v : V}

theorem class_windows (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hv : v ∈ L) (hi : i ≤ 20) :
    ∃ a : ℝ, a ≤ 0 ∧ HasSum (fun y : paritySet L v => W i (q y.val)) a := by
  let s := (class_finite (L := L) v 10).toFinset
  have hs (y : V) : y ∈ s ↔ y ∈ paritySet L v ∧ q y ≤ 10 := Set.Finite.mem_toFinset _
  refine ⟨∑ x ∈ s, W i (q x), ?_, ?_⟩
  · refine layer_cake s (fun x => cutoff i (q x)) (fun x => diff (q x))
      (fun x _ => cutoff_nonneg _ _) ?_
    intro d hpos
    have hib : (i : ℝ) ≤ 20 := by exact_mod_cast hi
    have hu : ((i : ℝ)-d)/10 ≤ 2 := by linarith
    by_cases hle : d ≤ 1
    · refine window_sum hd hm hc hv hu _ ?_
      intro y
      rw [Finset.mem_filter, hs, superlevel i _ hpos, and_iff_right hle]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by linarith [(abs_le.mp h2).2]⟩, h2⟩
    · simp [superlevel i _ hpos, hle]
  · let g : ↥s → paritySet L v := fun y => ⟨y.val, ((hs _).mp y.property).1⟩
    have hi' : Function.Injective g :=
      fun _ _ h => Subtype.ext (congrArg (fun a : paritySet L v => a.val) h)
    rw [← hi'.hasSum_iff]
    · have hh := hasSum_fintype (fun y : ↥s => W i (q y.val))
      rw [Finset.sum_subtype s (p := fun y => y ∈ s) (fun _ => Iff.rfl)]
      exact hh
    · intro y hy
      have hq : 10 < q y.val := by
        by_contra! hle
        exact hy ⟨⟨y.val, (hs _).mpr ⟨y.property, hle⟩⟩, rfl⟩
      exact W_outside hi (by linarith [le_abs_self (q y.val - 8)])

theorem full_windows [IsZLattice ℝ L] (hd : finrank ℝ V = 24)
    (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2) (hi : i ≤ 20) :
    ∃ a : ℝ, a ≤ 0 ∧ HasSum (fun y : L => W i (q y.val)) a := by
  let p := modTwo (Module.Free.chooseBasis ℤ L)
  choose a ha hrow using fun x => class_windows hd hm hc (p.rep_mem x) hi
  refine ⟨∑ x, a x, Finset.sum_nonpos (fun x _ => ha x), ?_⟩
  rw [← Complex.hasSum_ofReal, Complex.ofReal_sum]
  refine p.transversal.sum (f := fun v => (W i (q v) : ℂ)) (s := fun x => (a x : ℂ)) ?_
  intro x
  exact Complex.hasSum_ofReal.mpr ((translateClass (p.rep_mem x)).hasSum_iff.mpr (hrow x))

end
end Leech24.Window
