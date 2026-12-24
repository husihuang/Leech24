import Leech24.MissingThird

/-!
# The comparison refers to actual integral lifts, including the residue modulo four
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def through (p : ℕ) (B : ZVec) (h : ℤ) (s : ℕ) : Set ZVec :=
  {a | ∃ k ≤ s, a ∈ lifts p B h k}

def options (p : ℕ) (B : ZVec) (h : ℤ) (s : ℕ) : Set Choice :=
  {u | (touched u).card % 2 = phase B h ∧ sq p B u ≤ s}

def selected (p : ℕ) (B : ZVec) (h : ℤ) (keep : Choice → Prop) :=
  liftPoint p B '' {u ∈ options p B h (cutoff p) | keep u}

theorem exact_cost (hp : family p) (hr : Reduced p B) (u : Choice) :
    Frame.energy (liftPoint p B u) = sq p B u := by
  apply (degree_iff hp u (d := 2*degreeB p B u) (s := sq p B u) ?_).mpr
  · exact cost_double hr u
  rw [baseline hr,sq]
  ring

theorem all_options (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B) (hs : s ≤ cutoff p) :
    through p B h s = liftPoint p B '' options p B h s := by
  ext a
  constructor
  · rintro ⟨j,hj,ha,hc,hd⟩
    obtain ⟨z,rfl⟩ := (shift_rep _ _ _).mp ha
    obtain ⟨u,rfl⟩ := Ternary.complete hp (hj.trans hs) hd
    rw [shift_congruence hp he,translated_sum hr,phase_test] at hc
    refine ⟨u,⟨hc,?_⟩,rfl⟩
    rw [← exact_cost hp hr]
    exact hd.trans_le hj
  rintro ⟨u,⟨hu,hv⟩,rfl⟩
  refine ⟨_,hv,(shift_rep _ _ _).mpr ⟨_,rfl⟩,?_,exact_cost hp hr u⟩
  change 4 ∣ tot (shiftNum p B (translate p (base B) u))-2*h
  rwa [shift_congruence hp he,translated_sum hr,phase_test]

theorem through_finite (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (hs : s ≤ cutoff p) (h : ℤ) : (through p B h s).Finite := by
  rw [all_options hp hr he hs]
  exact (Set.toFinite _).image _

theorem selected_subset (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (keep : Choice → Prop) :
    selected p B h keep ⊆ through p B h (cutoff p) := by
  rw [all_options hp hr he le_rfl]
  exact Set.image_mono fun _ hu => hu.1

theorem no_overestimate (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (keep : Choice → Prop) (h : ℤ) (s : ℕ) :
    (selected p B h keep ∩ lifts p B h s).ncard ≤ (lifts p B h s).ncard := by
  by_cases hs : s ≤ cutoff p
  · exact Set.ncard_le_ncard Set.inter_subset_right
      ((through_finite hp hr he hs h).subset fun _ ha => ⟨s,le_rfl,ha⟩)
  have hn : selected p B h keep ∩ lifts p B h s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨ha,hb⟩
    obtain ⟨k,hk,hc⟩ := selected_subset hp hr he keep ha
    exact hs ((hb.2.2.symm.trans hc.2.2).trans_le hk)
  rw [hn,Set.ncard_empty]
  exact Nat.zero_le _

theorem missing_iff (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (keep : Choice → Prop) :
    missing p B (phase B h) keep ↔ selected p B h keep ⊂ through p B h (cutoff p) := by
  have hi : Function.Injective (liftPoint p B) :=
    (shift_inj hp B).comp (shift_unique p (base B))
  refine ⟨?_,?_⟩
  · rintro ⟨u,hu,hq,hk⟩
    refine ⟨selected_subset hp hr he keep,fun hh => ?_⟩
    have hv : liftPoint p B u ∈ through p B h (cutoff p) := by
      rw [all_options hp hr he le_rfl]
      exact ⟨u,⟨hu,hq⟩,rfl⟩
    obtain ⟨v,hv,heq⟩ := hh hv
    exact hk (by rw [← hi heq]; exact hv.2)
  rintro ⟨_,hn⟩
  by_contra h₀
  apply hn
  rw [all_options hp hr he le_rfl]
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨u,⟨hu,?_⟩,rfl⟩
  exact of_not_not fun hk => h₀ ⟨u,hu.1,hu.2,hk⟩

def below (p : ℕ) (B : ZVec) (h : ℤ) :=
  ∃ s : ℕ, 7*s < 32*p^2 ∧ (lifts p B h s).Nonempty

theorem below_iff (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (hf : ∀ i, close p B i ≤ b) :
    below p B h ↔ 7*(Frame.energy B + 4*p*phase B h*best (close p B) b 1) < 32*p^2 := by
  have hh := minimum_step hr (phase_bound B h) hf
  have cut (j : ℕ) (hj : 7*j < 32*p^2) : j ≤ cutoff p := by
    rcases hp with rfl|rfl <;> norm_num [cutoff] at hj ⊢ <;> omega
  constructor
  · rintro ⟨s,hs,a,ha⟩
    have hv : a ∈ through p B h s := ⟨s,le_rfl,ha⟩
    rw [all_options hp hr he (cut s hs)] at hv
    obtain ⟨u,⟨hu,hq⟩,_⟩ := hv
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((hh.2 ⟨u,hu,rfl⟩).trans hq)) hs
  intro hs
  obtain ⟨u,hu,hq⟩ := hh.1
  rw [← hq] at hs
  have hv : liftPoint p B u ∈ through p B h (sq p B u) := by
    rw [all_options hp hr he (cut _ hs)]
    exact ⟨u,⟨hu,le_rfl⟩,rfl⟩
  obtain ⟨s,hle,ha⟩ := hv
  exact ⟨s,lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hs,_,ha⟩

end
end Leech24.Comparison
