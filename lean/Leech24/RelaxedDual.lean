import Leech24.OddGap
import Leech24.RelaxedOutside
import Leech24.DualMinimum

/-!
# Dual minimum at squared covering radius 2.000001
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

open Leech24.Dual
variable [FiniteDimensional ℝ V] [DiscreteTopology L]
variable {v : V}
theorem unit_class (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hl : q y ≤ 2.56)
    (hv : v ∈ L) (ho : oddHeight y v) :
    ∃ w ∈ paritySet L v, q w < 7.99992 ∧ ⟪y,w⟫ = 1 := by
  obtain ⟨w,hw,hq⟩ := odd_short hd hm hc hy hl hv ho
  have hq' : q w ≤ 8 := by linarith only [hq]
  obtain ⟨k,hk⟩ := transfer_odd hy ho hw.2
  obtain ⟨h₁,h₂⟩ := short_height hl hq'
  have h₃ : ⟪y,w⟫ ≠ 3 := fun h => (not_lt.mpr hl) (height_three hd hm hc hy hw.1 hq' h)
  have h₄ : ⟪y,w⟫ ≠ -3 := by
    intro h
    apply not_lt.mpr hl
    exact height_three hd hm hc hy (L.neg_mem hw.1) (by rw [q_neg]; exact hq')
      (by rw [inner_neg_right, h]; norm_num)
  have hbound : -3 < k ∧ k < 2 := by
    exact_mod_cast (show -3 < (k : ℝ) ∧ (k : ℝ) < 2 by constructor <;> linarith)
  rcases (show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl | rfl
  · norm_num at hk
    exact (h₄ (by linarith)).elim
  · norm_num at hk
    exact ⟨-w, ⟨L.neg_mem hw.1, hw.2.neg hw.1⟩, by rwa [q_neg], by rw [inner_neg_right]; linarith⟩
  · norm_num at hk
    exact ⟨w,hw,hq,by linarith⟩
  · norm_num at hk
    exact (h₃ (by linarith)).elim

theorem height_four (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hne : y ≠ 0) (hw : w ∈ L)
    (hq : q w ≤ 8) (hh : ⟪y,w⟫ = 4) : 2.56 < q y := by
  by_contra! hl
  obtain ⟨u,hu,ho⟩ := exists_odd hd hm hc hy hne hl
  obtain ⟨v₀,hv₀,_,he₀⟩ := unit_class hd hm hc hy hl hu ho
  let S := {v ∈ L | ⟪y,v⟫ = 1}
  have hf : FiniteBalls S := (finite_balls L).subset (fun _ h => h.1)
  obtain ⟨v,⟨hv,he⟩,hmin⟩ := hf.exists_min ⟨v₀,hv₀.1,he₀⟩
  have hod : oddHeight y (w+v) := ⟨2, by rw [inner_add_right, hh, he]; norm_num⟩
  obtain ⟨z,⟨hz,t,ht,het⟩,hzq,hez⟩ := unit_class hd hm hc hy hl (L.add_mem hw hv) hod
  let a := t-v
  have ha : a ∈ L := L.sub_mem ht hv
  have hw' : w = a+a+v+z := by
    calc
      w = (w+v-z)-v+z := by abel
      _ = _ := by rw [het]; unfold a; abel
  have he' := hh
  rw [hw', inner_add_right, inner_add_right, inner_add_right, he, hez] at he'
  have hae : ⟪y,a⟫ = 1 := by linarith
  have h₀ := hmin a ⟨ha,hae⟩
  have h₁ := hm _ (L.add_mem ha hv) (nonzero_height (y := y)
    (by rw [inner_add_right, hae, he]; norm_num))
  have h₂ := hm _ (L.add_mem ha hz) (nonzero_height (y := y)
    (by rw [inner_add_right, hae, hez]; norm_num))
  have h₃ : 8 < q (a+v+z) := by
    by_contra! h
    exact (not_lt.mpr hl) (height_three hd hm hc hy (L.add_mem (L.add_mem ha hv) hz) h
      (by rw [inner_add_right, inner_add_right, hae, he, hez]; norm_num))
  have ht' := four_lengths a v z
  rw [← hw'] at ht'
  linarith

omit [FiniteDimensional ℝ V] in
theorem short_height (hl : q y ≤ 2.56) (hw : q w ≤ 8.000004) : -5 < ⟪y,w⟫ ∧ ⟪y,w⟫ < 5 := by
  have hh := (inner_sq_le y w).trans (mul_le_mul hl hw (q_nonneg _) (by norm_num))
  constructor <;> nlinarith

theorem dual_minimum
    (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2.000001)
    (hy : Dual L y) (hne : y ≠ 0) : 2.56 < q y := by
  by_contra! hl
  apply outside_cell hd hm hc hy hne
  refine short_test hc ?_
  rintro w ⟨hw,hq⟩
  by_cases he : w = 0
  · simp [he]
  have hm' := hm w hw he
  obtain ⟨n,hn⟩ := hy w hw
  have hh := (short_height hl hq).2
  have hn' : n < 5 := by exact_mod_cast hn ▸ hh
  by_cases hq : q w ≤ 8
  case neg =>
    have he : (n:ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    linarith only [hq,he,hn]
  rcases (show n ≤ 2 ∨ n = 3 ∨ n = 4 by omega) with h | rfl | rfl
  · have h' : (n : ℝ) ≤ 2 := by exact_mod_cast h
    linarith
  · norm_num at hn
    exact ((not_lt.mpr hl) (height_three hd hm hc hy hw hq hn)).elim
  · norm_num at hn
    exact ((not_lt.mpr hl) (height_four hd hm hc hy hne hw hq hn)).elim


end
end Leech24.Relaxed
