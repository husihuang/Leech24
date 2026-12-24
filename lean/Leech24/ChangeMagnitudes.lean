import Leech24.ChangeOrder
import Leech24.CenteredTerms

/-!
# Counts by absolute value of the reduced numerator
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def radiusAt (B : ZVec) (i : Ax) := (B i).natAbs
def close (p : ℕ) (B : ZVec) (i : Ax) := p-radiusAt B i
def far (p : ℕ) (B : ZVec) (i : Ax) := p+radiusAt B i
def many (B : ZVec) (j : ℕ) := (univ.filter fun i => radiusAt B i = j).card
def Seven (B : ZVec) := ∀ i, 1 ≤ radiusAt B i ∧ radiusAt B i ≤ 6

theorem Seven.reduced (hB : Seven B) : Reduced 7 B := by
  intro i
  have h := hB i
  unfold radiusAt at h
  omega

theorem small_radius (hB : Reduced p B) (i : Ax) : radiusAt B i ≤ p := by
  have := hB i
  unfold radiusAt
  omega

theorem close_bound (p : ℕ) (B : ZVec) (i : Ax) : close p B i ≤ p := Nat.sub_le _ _

theorem close_far (p : ℕ) (B : ZVec) (i : Ax) : close p B i ≤ far p B i := by
  unfold close far; omega

theorem Seven.upper (hB : Seven B) (i : Ax) : close 7 B i ≤ 6 := by
  unfold close
  have := hB i; omega

theorem Seven.upper_far (hB : Seven B) (i : Ax) : far 7 B i ≤ 13 := by
  unfold far
  have := hB i;omega

theorem many_eq (B : ZVec) (j : ℕ) :
    many B j = ∑ i, if radiusAt B i = j then 1 else 0 := by simp [many]

theorem many_pos : 0 < many B k ↔ ∃ i, radiusAt B i = k := by
  simp [many,card_pos,Finset.Nonempty]

theorem low_next (f : Ax → ℕ) (k : ℕ) :
    low f (k+1) = low f k + (univ.filter fun i => f i = k+1).card := by
  have hh (i : Ax) : (if f i ≤ k+1 then 1 else 0) = (if f i ≤ k then 1 else 0)
      + (if f i = k+1 then 1 else 0) := by split_ifs <;> omega
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  simpa only [low,sum_add_distrib,sum_boole,Nat.cast_id] using he

theorem low_close_zero (hB : Reduced p B) :
    low (close p B) 0 = many B p := by
  unfold low many
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,close]
  have := small_radius hB i
  omega

theorem low_close_next (hB : Reduced p B) (hs : s < p) :
    low (close p B) (s+1) = low (close p B) s + many B (p-1-s) := by
  rw [low_next,many]
  congr 2
  ext i
  simp only [mem_filter,mem_univ,true_and,close]
  have := small_radius hB i
  omega

theorem low_far_next (B : ZVec) (hs : 7 ≤ s) :
    low (far 7 B) (s+1) = low (far 7 B) s + many B (s-6) := by
  rw [low_next,many]
  congr 2
  ext i
  simp only [mem_filter,mem_univ,true_and,far]
  omega

theorem low_far_zero (hB : Seven B) (hs : s ≤ 7) : low (far 7 B) s = 0 := by
  rw [low,card_eq_zero,filter_eq_empty_iff]
  intro i _
  unfold far
  have := hB i
  omega

theorem energy_radius (B : ZVec) : Frame.energy B = ∑ i, radiusAt B i ^ 2 := by
  apply Int.ofNat_inj.mp
  rw [energy_int,normNum_eq,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by simp [radiusAt,sq_abs]

end
end Leech24.Comparison
