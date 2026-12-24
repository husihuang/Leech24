import Leech24.MissingThird

/-!
# Sharp test for the changes omitted at order seven
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def nearestOnly (B : ZVec) (u : Choice) : Prop :=
  ∀ i ∈ touched u, changeAt 7 (B i) (u i) = close 7 B i

/-- At order seven, retain the baseline, the single nearer switches
and pairs of nearer switches. The parity decides which ones apply. -/
def keep7 (B : ZVec) (u : Choice) : Prop :=
  (touched u).card ≤ 2 ∧ nearestOnly B u

theorem extra_step (hb : Seven B) (hu : ¬ nearestOnly B u) :
    best (far 7 B) 13 1 ≤ degreeB 7 B u := by
  unfold nearestOnly at hu
  push Not at hu
  obtain ⟨i,hi,he⟩ := hu
  have ht := degree_single 7 B u i
  rw [(cost_options hi 7 B).resolve_left he] at ht
  exact (best_le hb.upper_far i).trans ht

theorem many_steps (hb : Seven B) (hk : k ≤ (touched u).card) :
    best (close 7 B) 6 k ≤ degreeB 7 B u :=
  (best_lower hb.upper hk).trans (degree_lower _ _ _)

theorem can_skip (hb : Seven B) (hk : k ≤ 24) (hk' : 2 < k)
    (hc : Frame.energy B + 28*best (close 7 B) 6 k ≤ 352) :
    missing 7 B (k%2) (keep7 B) := by
  obtain ⟨S,hs,he⟩ := best_attained hb.upper hk
  refine ⟨adjust B S false,by rw [touched_adjust,hs],?_,?_⟩
  · change Frame.energy B + 28*degreeB 7 B _ ≤ 352
    simpa only [degree_adjust hb.reduced,Bool.false_eq_true,if_false,he] using hc
  intro h
  have := h.1
  rw [touched_adjust,hs] at this
  omega

theorem extra_bound (hb : Seven B) : 8 ≤ best (far 7 B) 13 1 := by
  obtain ⟨i,hi⟩ := best_one hb.upper_far
  rw [← hi,far]
  have := hb i
  omega

theorem even_missing7 (hb : Seven B) (hc : 224 ≤ Frame.energy B) :
    missing 7 B 0 (keep7 B) ↔ Frame.energy B + 28*best (close 7 B) 6 4 ≤ 352 := by
  constructor
  · rintro ⟨u,ht,hu,hn⟩
    change Frame.energy B + 28*degreeB 7 B u ≤ 352 at hu
    by_cases hh : (touched u).card ≤ 2
    · have he := extra_step hb (fun h => hn ⟨hh,h⟩ : ¬nearestOnly B u)
      have := extra_bound hb
      omega
    have := many_steps hb (u := u) (show 4 ≤ (touched u).card by omega)
    omega
  exact can_skip hb (by decide : 4 ≤ 24) (by decide)

theorem odd_missing7 (hb : Seven B) :
    missing 7 B 1 (keep7 B) ↔
      Frame.energy B + 28*min (best (far 7 B) 13 1) (best (close 7 B) 6 3) ≤ 352 := by
  constructor
  · rintro ⟨u,_,hu,hn⟩
    change Frame.energy B + 28*degreeB 7 B u ≤ 352 at hu
    by_cases hh : (touched u).card ≤ 2
    · have he := extra_step hb (fun h => hn ⟨hh,h⟩ : ¬nearestOnly B u)
      omega
    have := many_steps hb (u := u) (show 3 ≤ (touched u).card by omega)
    omega
  intro hl
  rcases le_total (best (close 7 B) 6 3) (best (far 7 B) 13 1) with he|he
  · rw [min_eq_right he] at hl
    exact can_skip hb (by decide : 3 ≤ 24) (by decide) hl
  rw [min_eq_left he] at hl
  obtain ⟨i,hi⟩ := best_one hb.upper_far
  refine ⟨adjust B {i} true,by rw [touched_adjust,card_singleton],?_,?_⟩
  · change Frame.energy B + 28*degreeB 7 B _ ≤ 352
    simpa only [degree_adjust hb.reduced,if_true,sum_singleton,hi] using hl
  intro h
  have ht := h.2 i (by rw [touched_adjust];simp)
  rw [cost_adjust hb.reduced (mem_singleton_self i) true,if_pos rfl,close,far] at ht
  have := hb i
  omega

theorem missing7 (hb : Seven B) (ht : t ≤ 1)
    (hc : 224 ≤ Frame.energy B + 28*t*best (close 7 B) 6 1) :
    missing 7 B t (keep7 B) ↔
      Frame.energy B + 28*(if t = 0 then best (close 7 B) 6 4
        else min (best (far 7 B) 13 1) (best (close 7 B) 6 3)) ≤ 352 := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
  · rw [if_pos rfl]
    exact even_missing7 hb (by simpa using hc)
  rw [if_neg (by decide : (1:ℕ) ≠ 0)]
  exact odd_missing7 hb

end
end Leech24.Comparison
