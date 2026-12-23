import Leech24.ShiftNormal
import Leech24.DualLower
import Leech24.ExtraHeight

/-!
# The section at height three halves cannot occur inside the cell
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

theorem outside_cell (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hne : y ≠ 0) :
    y ∉ cell L := by
  intro hyc
  have hq := cell_dual hd hm hc hy hne hyc
  have hle := cell_bound hc hyc
  have ht : integral ((3/2 : ℝ)-1/2) := ⟨1, by norm_num⟩
  have hpt : (slice L y (3/2)).Nonempty := by
    have hpos := q_pos hne
    exact ⟨_, shrink hyc (by positivity : 0 ≤ (3/2)/q y)
      ((div_le_one hpos).mpr (by linarith)), at_height hne _⟩
  obtain ⟨p,s,h,he⟩ := section_sites hd hc hpt
  have hg := half_gap ht hy
  have hl := h.lower he hg
  have hp : 2-0.000013 < q p := by
    by_contra! hh
    have hu := h.upper hm (R := 2-0.000013) (by norm_num) (by norm_num)
      (by linarith only [hh]) y
    linarith only [hu,hl,hle]
  obtain ⟨z,hz,hn,hu⟩ := h.extra hd hc hp
  have ha (x) (hx : x ∈ s) : x ∈ L ∧ q (x-p) ≤ 2.000001 := by
    obtain ⟨hx',heq⟩ := active_iff.mp (h.2.2.2 x hx)
    exact ⟨hx',heq.trans_le (cell_bound hc h.1)⟩
  have hh := extra_height hm hz ha hu h.2.1 hn y
  rw [sum_insert hn,inner_sub_right,he] at hh
  linarith only [hh,hg z hz,hle,hl]

theorem exists_odd (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hne : y ≠ 0) (hl : q y ≤ 2.56) :
    ∃ v ∈ L, oddHeight y v := by
  by_contra! h
  have ht : Dual L ((1/2 : ℝ) • y) := by
    intro v hv
    obtain ⟨n,hn⟩ := hy _ hv
    rcases Int.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · refine ⟨k, ?_⟩
      rw [real_inner_smul_left, hn, hk]
      push_cast
      ring
    · exfalso
      apply h v hv
      refine ⟨k, ?_⟩
      rw [hn, hk]
      push_cast
      ring
  have hh := coarse hd hm hc ht (smul_ne_zero (by norm_num) hne)
  rw [q_smul] at hh
  linarith


end
end Leech24.Relaxed
