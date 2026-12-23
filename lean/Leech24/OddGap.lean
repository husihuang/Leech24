import Leech24.ThickShell
import Leech24.RelaxedHeightThree

/-!
# A uniform gap on every odd-height parity class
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

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem thick_inner (hm : MinSq (L : Set V) 4) (hx : x ∈ thick L v) (hz : z ∈ thick L v)
    (hne : x ≠ z) (hop : x ≠ -z) : |⟪x,z⟫| ≤ 0.0544 := by
  obtain ⟨ha,hb⟩ := parity_two_sided hm hz.1.1 (hx.1.2.symm.trans hz.1.2) hne hop
  rw [q_sub] at ha
  rw [q_add] at hb
  rw [abs_le]; constructor <;> linarith only [ha,hb,hx.2,hz.2]

theorem odd_short (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hl : q y ≤ 2.56)
    (hv : v ∈ L) (ho : oddHeight y v) :
    ∃ w ∈ paritySet L v, q w < 7.99992 := by
  by_contra! hall
  obtain ⟨f,hf,hn⟩ := thick_family hd hc hv hall
  let g (i) := if 0 ≤ ⟪y,f i⟫ then f i else -f i
  have hg (i) : 1 ≤ ⟪y,g i⟫ := by
    obtain ⟨k,hk⟩ := transfer_odd hy ho (hf i).1.2
    unfold g
    split
    · have ht : 0 ≤ k := by
        by_contra! hh
        have hb : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith
      linarith only [hk,show (0:ℝ) ≤ k by exact_mod_cast ht]
    rw [inner_neg_right]
    have ht : k ≤ -1 := by
      by_contra! hh
      have hb : (0:ℝ) ≤ k := by exact_mod_cast (show 0 ≤ k by omega)
      linarith
    linarith only [hk,show (k:ℝ) ≤ -1 by exact_mod_cast ht]
  have hh (i j) : ⟪g i,g j⟫ ≤ (@ite ℝ (j=i) (Classical.propDecidable _) 8 0) + 0.0544 + (0+0)/2 := by
    by_cases he : j=i
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq,← q]
      unfold g; split <;> first | linarith only [(hf i).2] | rw [q_neg]; linarith only [(hf i).2]
    rw [if_neg he]
    obtain ⟨hne,hop⟩ := hn i j (Ne.symm he)
    have ht := abs_le.mp (thick_inner hm (hf i) (hf j) hne hop)
    unfold g; split_ifs <;> (try simp only [inner_neg_left,inner_neg_right]) <;> linarith only [ht.1,ht.2]
  have hu := weighted_sum (R:=8) (c:=0.0544) univ g (fun _ => 1) (fun _ => 0) (fun _ _ => zero_le_one)
    (fun i _ j _ => hh i j)
  have hq : q (∑ i, g i) ≤ 24*8 + 0.0544*24^2 := by
    norm_num at hu ⊢
    exact hu
  have he : 24 ≤ ⟪y,∑ i, g i⟫ := by
    rw [inner_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => hg i)
  have ht := (inner_sq_le y _).trans (mul_le_mul hl hq (q_nonneg _) (by norm_num))
  linarith only [ht,pow_le_pow_left₀ (by norm_num) he 2]

end
end Leech24.Relaxed
