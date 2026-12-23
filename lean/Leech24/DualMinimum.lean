import Leech24.OddHeight

/-!
# The dual minimum in dimension 24

A violating short normal has integral height 3 or 4 by Cauchy.
Height 3 is eliminated by the balanced face. Height 4 is eliminated
by a parallelogram identity on two additional parity representatives.
-/
namespace Leech24
noncomputable section
open Module Voronoi
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {y w : V}

namespace Dual

theorem four_lengths (a v z : V) :
    q a + q (a+v) + q (a+z) + q (a+v+z) = q (a+a+v+z) + q v + q z := by
  simp only [q_add, inner_add_left, real_inner_self_eq_norm_sq]
  unfold q
  ring

theorem nonzero_height {x : V} (h : ⟪y,x⟫ = 2) : x ≠ 0 := by
  rintro rfl
  norm_num at h

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem height_four (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hne : y ≠ 0) (hw : w ∈ L)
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

end Dual

/-- Section 1.2. There is no determinant or primitivity hypothesis. -/
theorem dual_minimum [FiniteDimensional ℝ V] [DiscreteTopology L]
    (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hy : Dual L y) (hne : y ≠ 0) : 2.56 < q y := by
  by_contra! hl
  apply Dual.outside_cell hd hm hc hy hne
  refine short_test hc ?_
  rintro w ⟨hw,hq⟩
  by_cases he : w = 0
  · simp [he]
  have hm' := hm w hw he
  obtain ⟨n,hn⟩ := hy w hw
  have hh := (Dual.short_height hl hq).2
  have hn' : n < 5 := by exact_mod_cast hn ▸ hh
  rcases (show n ≤ 2 ∨ n = 3 ∨ n = 4 by omega) with h | rfl | rfl
  · have h' : (n : ℝ) ≤ 2 := by exact_mod_cast h
    linarith
  · norm_num at hn
    exact ((not_lt.mpr hl) (Dual.height_three hd hm hc hy hw hq hn)).elim
  · norm_num at hn
    exact ((not_lt.mpr hl) (Dual.height_four hd hm hc hy hne hw hq hn)).elim

end
end Leech24
