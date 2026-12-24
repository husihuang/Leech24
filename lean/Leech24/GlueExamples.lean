import Leech24.GlueSwitch

/-!
# Both strict local limitations of the four-line switch
-/
namespace Leech24.SwitchTest
noncomputable section
open Module
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}
variable {x x' : Ambient} {g h t : GroupNo} {i j : LineNo}

theorem unique_short (hx : form e x < 1) (hy : form e x' ≤ 1)
    (h₂ : (2:ℝ) • x ∈ M e) (he : x-x' ∈ M e) : x = x' ∨ x = -x' := by
  by_contra! hn
  have hp : x+x' ∈ M e := by
    rw [two_smul] at h₂
    have ht := (M e).sub_mem h₂ he
    rwa [add_sub_assoc,sub_sub_cancel] at ht
  have ha := lower hp (fun h => hn.2 (eq_neg_of_add_eq_zero_left h))
  have hb := lower he (sub_ne_zero.mpr hn.1)
  linarith only [ha,hb,parallelogram e x x',hx,hy]

def totalDeviation (e : Bool) (g : GroupNo) :=
  ∑ i, 100 * (form e (line g i)-1)

theorem first :
    (∀ g, totalDeviation false g = 8) ∧
    (∀ g i, form false (line g i) = 102/100) ∧
    (∀ g, form false (short g) = 98/100 ∧ ∀ i, line g i-short g ∈ M false) := by
  refine ⟨fun g => ?_,fun g i => ?_,fun g => ?_⟩
  · norm_num [totalDeviation,table_H2,coefficient,LineNo]
  · have ht := table_H2 false g i
    norm_num [coefficient] at ht
    linarith
  obtain ⟨hh,ht⟩ := short_coset (e := false) (g := g) (Or.inl rfl)
  norm_num [depth] at hh
  exact ⟨by linarith,ht⟩

theorem second_input (hg : g ≠ 1) :
    totalDeviation true g = 4 ∧
    (∀ i, form true (line g i) = 101/100) ∧
    form true (short g) = 99/100 ∧
    ∀ i, line g i-short g ∈ M true := by
  obtain ⟨hh,ht⟩ := short_coset (e := true) (g := g) (Or.inr hg)
  norm_num [depth] at hh
  refine ⟨?_,fun i => ?_,by linarith,ht⟩
  · norm_num [totalDeviation,table_H2,coefficient,hg,LineNo]
  have he := table_H2 true g i
  norm_num [coefficient,hg] at he
  linarith

theorem second :
    line 0 0-line 2 0 ∉ M true ∧
    form true (line 1 0) = 98/100 ∧
    (∀ i, i ≠ 0 → form true (line 1 i) = 102/100) ∧
    ∀ g : GroupNo, g ≠ 1 →
      form true (short g) = 99/100 ∧
      (∀ i, form true (line g i) = 101/100 ∧ line g i - short g ∈ M true) ∧
      ∀ i, line 1 i = (1/2:ℝ) • ∑ j, (sign g 1 i j:ℝ) • line g j := by
  refine ⟨by rw [cosets];decide,?_,fun i hi => ?_,fun g hg => ?_⟩
  · have ht := table_H2 true 1 0
    norm_num [coefficient] at ht
    linarith
  · have ht := table_H2 true 1 i
    norm_num [coefficient,hi] at ht
    linarith
  obtain ⟨_,ha,hb,hc⟩ := second_input hg
  exact ⟨hb,fun i => ⟨ha i,hc i⟩,half_sum hg⟩

end
end Leech24.SwitchTest
