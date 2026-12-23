import Leech24.WindowGlobal
import Leech24.SelectedSum

/-!
# Closed windows contain the chosen pair, including the endpoint case
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Tiling Tiling.Near
variable {L E : Submodule ℤ Space} {v w x y : Space} {i : ℕ}

variable [DiscreteTopology L]

open Window
variable {u : ℝ}
theorem window_weight (hm : MinSq (L : Set Space) 4)
    (hv : v ∈ L) (hu : u ≤ 2)
    (s : Finset Space) (hs : ∀ y, y ∈ s ↔ y ∈ paritySet L v ∧ |q y - 8| ≤ u)
    (hn : s.Nonempty) : ∑ y ∈ s, mark L y = 2 := by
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
  have ht := class_sum hv hnz
  have hz (y : paritySet L v) (hy : y ∉ Set.range g) : mark L y.val = 0 := by
    by_contra h
    have hm' := minimum y.property.1 h (show x ∈ paritySet L y.val from
      ⟨hxv.1,y.property.2.symm.trans hxv.2⟩)
    apply hy
    refine ⟨⟨y.val, (hs _).mpr ⟨y.property,?_⟩⟩, rfl⟩
    rcases le_total (q y.val) 8 with he|he
    · exact support_in_window hm hxv y.property hxu he
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [hm',(abs_le.mp hxu).2]
  have hf : HasSum (fun y : ↥s => mark L y.val) 2 := (hi.hasSum_iff hz).mpr ht
  have hh := (hasSum_fintype _).unique hf
  rw [Finset.sum_subtype s (p := fun y => y ∈ s) (fun _ => Iff.rfl)]
  exact hh

def diff (L : Submodule ℤ Space) (x : Space) := h (dev (q x)) - 24 * mark L x

theorem window_sum (hm : MinSq (L : Set Space) 4)
    (hv : v ∈ L) (hu : u ≤ 2)
    (s : Finset Space) (hs : ∀ y, y ∈ s ↔ y ∈ paritySet L v ∧ |q y - 8| ≤ u) :
    ∑ y ∈ s, diff L y ≤ 0 := by
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he]
  have hS : (s : Set Space) ⊆ paritySet L v := fun _ hy => ((hs _).mp hy).1
  have hr (x) (hx : x ∈ (s : Set Space)) := ((hs _).mp hx).2.trans hu
  have hneg (x) (hx : x ∈ (s : Set Space)) : -x ∈ (s : Set Space) := by
    obtain ⟨h1, h2⟩ := (hs _).mp hx
    exact (hs _).mpr ⟨⟨L.neg_mem h1.1, h1.2.neg h1.1⟩, by rwa [q_neg]⟩
  have hh := vector_sum (by simp [Space,Ax]) hm hS hr hneg
  have hh' : ∑ x ∈ s, h (dev (q x)) ≤ 48 := by
    rw [Finset.sum_subtype s (p := fun y => y ∈ (s : Set Space)) (fun _ => Iff.rfl)]
    exact hh
  unfold diff
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, window_weight hm hv hu s hs hn]
  linarith

def W (L : Submodule ℤ Space) (i : ℕ) (x : Space) := Window.cutoff i (q x) * diff L x

omit [DiscreteTopology L] in
theorem W_outside (hi : i ≤ 20) (ha : 2 ≤ |q x-8|) : W L i x = 0 := by
  have hib : (i : ℝ) ≤ 20 := by exact_mod_cast hi
  have hh : (i : ℝ) - 10*|q x-8| ≤ 0 := by linarith
  simp [W, Window.cutoff, max_eq_left hh]

theorem class_windows (hm : MinSq (L : Set Space) 4)
    (hv : v ∈ L) (hi : i ≤ 20) :
    ∃ a : ℝ, a ≤ 0 ∧ HasSum (fun y : paritySet L v => W L i y.val) a := by
  let s := (class_finite (L := L) v 10).toFinset
  have hs (y : Space) : y ∈ s ↔ y ∈ paritySet L v ∧ q y ≤ 10 := Set.Finite.mem_toFinset _
  refine ⟨∑ x ∈ s, W L i x, ?_, ?_⟩
  · refine layer_cake s (fun x => Window.cutoff i (q x)) (fun x => diff L x)
      (fun x _ => cutoff_nonneg _ _) ?_
    intro d hpos
    have hib : (i : ℝ) ≤ 20 := by exact_mod_cast hi
    have hu : ((i : ℝ)-d)/10 ≤ 2 := by linarith
    by_cases hle : d ≤ 1
    · refine window_sum hm hv hu _ ?_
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
    · have hh := hasSum_fintype (fun y : ↥s => W L i y.val)
      rw [Finset.sum_subtype s (p := fun y => y ∈ s) (fun _ => Iff.rfl)]
      exact hh
    · intro y hy
      have hq : 10 < q y.val := by
        by_contra! hle
        exact hy ⟨⟨y.val, (hs _).mpr ⟨y.property, hle⟩⟩, rfl⟩
      exact W_outside hi (by linarith [le_abs_self (q y.val - 8)])

theorem full_windows [IsZLattice ℝ L]
    (hm : MinSq (L : Set Space) 4) (hi : i ≤ 20) :
    ∃ a : ℝ, a ≤ 0 ∧ HasSum (fun y : L => W L i y.val) a := by
  let p := modTwo (Module.Free.chooseBasis ℤ L)
  choose a ha hrow using fun x => class_windows hm (p.rep_mem x) hi
  refine ⟨∑ x, a x, Finset.sum_nonpos (fun x _ => ha x), ?_⟩
  rw [← Complex.hasSum_ofReal, Complex.ofReal_sum]
  refine p.transversal.sum (f := fun v => (W L i v : ℂ)) (s := fun x => (a x : ℂ)) ?_
  intro x
  exact Complex.hasSum_ofReal.mpr ((translateClass (p.rep_mem x)).hasSum_iff.mpr (hrow x))


end
end Leech24.Selection
