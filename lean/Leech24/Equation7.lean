import Leech24.Means
import Leech24.MixedLower
import Leech24.SwitchCount

/-!
# Equation (7), including the averaged lower bound over all source classes
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

theorem Q_favorable {X : Type*} {s : Finset X} {f : X → ℝ} (hs : s.card ≤ 24)
    (hf : ∀ x ∈ s, f x ≤ 1) :
    Q (nPos s f) (meanU s f) (meanV s f) ≤ (favorable s f).card := by
  have hcnt := nPos_card s f
  have hz : (negGroup s f).card ≤ 24 - nPos s f := by omega
  have hh := Q_bound (groups s f).1 (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => hf x (Finset.mem_filter.mp hx).1)
    (fun _ hx => le_of_not_gt (Finset.mem_filter.mp hx).2)
    (meanU_sum s f) (meanU_bounds zero_le_one hf).2 hz (meanV_sum hs f)
  rw [(groups s f).2] at hh
  exact hh

def score (g : ℝ) (l : Set V) := 2 - dev l / g

def depth (g : ℝ) (l : Set V) := -dev l / g

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem depth_lower (hg : 0 < g) (hgap : Gap L g) (hc : c ∈ centers L) : 1 ≤ depth g c := by
  obtain ⟨⟨_,hm⟩,_,h₁⟩ := mem_center.mp hc
  have h₂ : dev c ≤ -g ∨ g ≤ dev c := hgap _ hm
  rw [depth,le_div_iff₀ hg]
  rcases h₂ with h | h <;> linarith

theorem score_le (hm : MinSq (L : Set V) 4) (hg : 0 < g) (hc : c ∈ centers L)
    (hl : l ∈ longs L g r c) : score g l ≤ 2-depth g c :=
  sub_le_sub_left (div_le_div_of_nonneg_right (long_lower hm hg hc hl) hg.le) _

theorem score_bounds (hg : 0 < g) (hl : l ∈ longs L g 5 c) :
    -3 < score g l ∧ score g l ≤ 1 := by
  obtain ⟨_,_,ha,hb⟩ := mem_long.mp hl
  have h₁ := (div_lt_iff₀ hg).mpr hb
  have h₂ := (le_div_iff₀ hg).mpr (by linarith : 1*g ≤ dev l)
  unfold score
  constructor <;> linarith

theorem five_count (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hc : c ∈ centers L) :
    (longs L g 5 c).card ≤ 24 :=
  (Finset.card_le_card (longs_mono hg (by norm_num : (5 : ℝ) ≤ 6) c)).trans
    (long_count hd hm hg hg' hc)

theorem favorable_eligible (hg : 0 < g) (c : Set V) :
    favorable (longs L g 5 c) (score g) = eligible L g c := by
  apply Finset.filter_congr
  intro s hs
  have hn := (Finset.mem_powersetCard.mp hs).2
  unfold score
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Finset.sum_div,nsmul_eq_mul,hn]
  norm_num
  rw [div_lt_iff₀ hg]

def quota (L : Submodule ℤ V) [DiscreteTopology L] (g : ℝ) (c : Set V) :=
  let s := longs L g 5 c
  let f := score (V := V) g
  Q (nPos s f) (meanU s f) (meanV s f)

theorem equation7 (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hg : 0 < g) (hg' : g ≤ 0.08) (hgap : Gap L g) :
    ∑ c ∈ sources L g, quota L g c ≤ 4048 * ((receivers L g).card : ℝ) := by
  calc
    _ ≤ ∑ c ∈ sources L g, ((eligible L g c).card : ℝ) := by
      refine Finset.sum_le_sum fun c h => ?_
      rw [← favorable_eligible hg]
      exact Q_favorable (five_count hd hm hg hg' (Finset.mem_filter.mp h).1)
        (fun _ hl => (score_bounds hg hl).2)
    _ ≤ _ := by exact_mod_cast qualifying_count hd hm hc hg hg' hgap


end
end Leech24.Switch
