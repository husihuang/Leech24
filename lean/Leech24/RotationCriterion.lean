import Leech24.ProfileDecisions
import Leech24.BlockRotation

/-!
# A criterion for detecting a wrong sign after the change of generator
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

/-- A lift of the least possible squared norm at seven must use the
even number (zero) of switches. -/
theorem seven_least (hr : Seven B) (he : 2 ∣ tot B)
    (hs : s ≤ cutoff 7) (ha : (lifts 7 B h s).Nonempty) :
    Frame.energy B ≤ s ∧ (Frame.energy B = s → 4 ∣ tot B-2*h) := by
  obtain ⟨a,ha⟩ := ha
  have hv : a ∈ through 7 B h s := ⟨s,le_rfl,ha⟩
  rw [all_options (Or.inr rfl) hr.reduced he hs] at hv
  obtain ⟨u,⟨ht,hq⟩,_⟩ := hv
  have hl := (minimum_step hr.reduced (phase_bound B h) hr.upper).2 ⟨u,ht,rfl⟩
  have hu : Frame.energy B + 28*phase B h*best (close 7 B) 6 1 ≤ s := hl.trans hq
  refine ⟨(Nat.le_add_right _ _).trans hu,fun hs' => ?_⟩
  have hz : 0 < best (close 7 B) 6 1 := by
    obtain ⟨j,hj⟩ := best_one hr.upper
    rw [← hj,close]
    have := hr j
    omega
  have hp : phase B h = 0 := by
    by_contra hn
    have h₁ : phase B h = 1 := by have := phase_bound B h;omega
    rw [h₁] at hu
    omega
  unfold phase tag at hp
  omega

theorem seven_positive (hr : Seven B) (he : 2 ∣ tot B) (h : ℤ)
    (hc : Frame.energy B ≤ cutoff 7) :
    0 < (lifts 7 B h (Frame.energy B)).ncard ↔ 4 ∣ tot B-2*h := by
  have hf : (lifts 7 B h (Frame.energy B)).Finite :=
    (through_finite (Or.inr rfl) hr.reduced he hc h).subset fun _ ha => ⟨_,le_rfl,ha⟩
  rw [Set.ncard_pos hf]
  exact ⟨fun ha => (seven_least hr he hc ha).2 rfl,
    fun hh => ⟨B,fun i => by simp,hh,rfl⟩⟩

def diff (B : ZVec) (h h' : ℤ) :=
  ∃ s ≤ cutoff 7, (lifts 7 B h s).ncard ≠ (lifts 7 B h' s).ncard

theorem diff_iff (hr : Seven B) (he : 2 ∣ tot B) (h h' : ℤ) :
    diff B h h' ↔ (¬2 ∣ h'-h) ∧ Frame.energy B ≤ 352 := by
  constructor
  · rintro ⟨s,hs,hne⟩
    constructor
    · intro hd
      apply hne
      have hi : lifts 7 B h s = lifts 7 B h' s := by
        ext a
        have ht : 4 ∣ tot a-2*h ↔ 4 ∣ tot a-2*h' := by omega
        simp only [lifts,Set.mem_setOf_eq,ht]
      rw [hi]
    by_contra! hq
    have hz (k : ℤ) : lifts 7 B k s = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro ha
      exact (Nat.not_le_of_lt hq) ((seven_least hr he hs ha).1.trans hs)
    exact hne (by rw [hz,hz])
  rintro ⟨hd,hc⟩
  refine ⟨Frame.energy B,hc,?_⟩
  intro hn
  have h₀ := seven_positive hr he h hc
  have h₁ := seven_positive hr he h' hc
  rw [hn] at h₀
  omega

theorem centered_lifts (b : ZVec) (h : ℤ) (s : ℕ) :
    lifts 7 (fun i => center 7 (b i)) h s = lifts 7 b h s := by
  ext a
  have hh (i : Ax) : 2*((7:ℕ):ℤ) ∣ a i-center 7 (b i) ↔
      2*((7:ℕ):ℤ) ∣ a i-b i := by
    have ht := (center_spec (Or.inr rfl : Frame.Small 7) (b i)).1
    omega
  simp only [lifts,Set.mem_setOf_eq,hh]

def incorrect (D : Parts) (w : Word) (k h : ℤ) :=
  ∃ s ≤ cutoff 7,
    (lifts 7 (residue 7 k ((rotate D).labels 7) w) h s).ncard ≠
    (lifts 7 (residue 7 (2*k) (D.labels 7) w) h s).ncard

theorem incorrect_diff (D : Parts) (w : Word) (k h : ℤ) :
    incorrect D w k h ↔ diff (baseVec 7 k ((rotate D).labels 7) w) h
      (h + width w D.B + width w D.C) := by
  have ht (s : ℕ) := rotation D w k h (h + width w D.B + width w D.C) (by omega) s
  unfold incorrect diff baseVec
  simp only [centered_lifts,ht]

end
end Leech24.Comparison
