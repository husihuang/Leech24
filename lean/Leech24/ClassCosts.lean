import Leech24.RadialCosts

/-!
# Using (7) with a coefficient vector satisfying (8)
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

variable [FiniteDimensional ℝ V] [DiscreteTopology L]
variable {a : Coeff}

def cost (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) (a : Coeff) (c : Set V) :=
  a.short (depth g c) + ∑ l ∈ longs L g 5 c, a.long (score g l)

theorem source_cost (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g) (ha : a.Valid)
    (hc : c ∈ centers L) (h : -dev c < 2*g) :
    a.c₆ * quota L g c ≤ cost L g a c := by
  let s := longs L g 5 c
  let f := score (V := V) g
  have hs : s.card ≤ 24 := five_count hd hm hg hg' hc
  have hd' : depth g c < 2 := (div_lt_iff₀ hg).mpr h
  have hu := meanU_bounds (s := s) (f := f) (by linarith : 0 ≤ 2-depth g c)
    (fun _ hl => score_le hm hg hc hl)
  have hv := meanV_bounds (f := f) hs (fun _ hl => (score_bounds hg hl).1.le)
  have hn := nPos_card s f
  have hx := ha.2.2 (nPos s f) (by omega) _ _ _ (depth_lower hg hgap hc) hd'.le
    hu.1 hu.2 hv.1 hv.2
  unfold Coeff.test at hx
  change a.c₆ * Q (nPos s f) (meanU s f) (meanV s f) ≤
    a.short (depth g c) + ∑ l ∈ s, a.long (f l)
  rw [Coeff.short,if_pos hd',Coeff.long_sum a s hs]
  linarith

theorem cost_lower (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g) (ha : a.Valid)
    (hc : c ∈ centers L) :
    (if -dev c < 2*g then a.c₆ * quota L g c else 0) -
      (if 2*g ≤ -dev c ∧ -dev c < 4*g then 4048*a.c₆ else 0) ≤ cost L g a c := by
  rcases lt_or_ge (-dev c) (2*g) with h | h
  · rw [if_pos h, if_neg (fun hh => not_le.mpr h hh.1),sub_zero]
    exact source_cost hd hm hg hg' hgap ha hc h
  · rw [if_neg (not_lt.mpr h),zero_sub]
    simpa only [cost,depth,h,true_and,div_lt_iff₀ hg] using
      Coeff.deep_sum ha.1 _ (five_count hd hm hg hg' hc) (score g)
      (d := depth g c) ((le_div_iff₀ hg).mpr h) (fun _ hl => score_le hm hg hc hl)

theorem total_cost (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hg : 0 < g) (hg' : g ≤ 0.08)
    (hgap : Gap L g) (ha : a.Valid) :
    0 ≤ ∑ c ∈ centers L, cost L g a c := by
  refine le_trans ?_ (Finset.sum_le_sum fun c h => cost_lower hd hm hg hg' hgap ha h)
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonpos_left (equation7 hd hm hc hg hg' hgap) ha.2.1
  unfold sources receivers at hh
  linarith


end
end Leech24.Switch
