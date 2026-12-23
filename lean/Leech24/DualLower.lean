import Leech24.SectionSites

/-!
# Two lower thresholds for a nonzero dual vector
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

theorem coarse (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hne : y ≠ 0) :
    1.49 < q y := by
  obtain ⟨x,hx,hp⟩ := nearest L (((1/2 : ℝ)/q y) • y)
  have he : ⟪y, ((1/2 : ℝ)/q y) • y - x⟫ = 1/2 - ⟪y,x⟫ := by
    rw [inner_sub_right, at_height hne]
  have ht : integral ((1/2-⟪y,x⟫)-1/2) := by
    obtain ⟨n,hn⟩ := hy x hx
    exact ⟨-n, by rw [hn, Int.cast_neg]; ring⟩
  obtain ⟨p,s,hs,ha⟩ := section_sites hd hc (y := y)
    (a := 1/2-⟪y,x⟫) ⟨_,hp,he⟩
  have hg := half_gap ht hy 0 L.zero_mem
  rw [inner_zero_right,zero_sub,neg_sq] at hg
  have hl := hs.lower ha (half_gap ht hy)
  have hu := hs.upper hm le_rfl (by norm_num)
    (by linarith only [cell_bound hc hs.1]) y
  linarith only [hg,hl,hu]

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem fraction_gap (ht : 1.49 ≤ a) (hu : a ≤ 1.5)
    (hy : Dual L y) (x : V) (hx : x ∈ L) : 0.49^2 ≤ (⟪y,x⟫-a)^2 := by
  rcases integer_gap (hy _ hx) with h|h
  · rw [← neg_sq (⟪y,x⟫-a)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

theorem cell_dual (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hn : y ≠ 0)
    (hp : y ∈ cell L) : 1.5 ≤ q y := by
  have hh := coarse hd hm hc hy hn
  by_contra! hu
  obtain ⟨p,s,h,ha⟩ := section_sites hd hc (y := y) (a := q y)
    ⟨y,hp,real_inner_self_eq_norm_sq _⟩
  have hl := h.lower ha (fraction_gap hh.le hu.le hy)
  have ht := h.upper hm le_rfl (by norm_num) (by linarith only [cell_bound hc h.1]) y
  linarith only [hl,ht,hu,pow_le_pow_left₀ (by norm_num) hh.le 2]

end
end Leech24.Relaxed
