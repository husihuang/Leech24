import Leech24.ChangeMagnitudes

/-!
# Parity and degree of an arbitrary set of changes in (B7)
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def touched (u : Choice) := univ.filter (fun i => u i ≠ 0)
def phase (B : ZVec) (h : ℤ) := ((tag B h) % 2).toNat

def adjust (B : ZVec) (S : Finset Ax) (useFar : Bool) : Choice :=
  fun i => if i ∈ S then
    if B i < 0 then (if useFar then 1 else 2) else (if useFar then 2 else 1)
    else 0

theorem phase_bound (B : ZVec) (h : ℤ) : phase B h ≤ 1 := by unfold phase;omega

theorem touched_mem : i ∈ touched u ↔ u i ≠ 0 := by simp [touched]

theorem phase_sign (u : Choice) : 2 ∣ signB u - ((touched u).card:ℤ) := by
  rw [touched,Finset.natCast_card_filter,signB,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  unfold move
  split_ifs <;> first | contradiction | norm_num

theorem phase_test (B : ZVec) (h : ℤ) (u : Choice) :
    2 ∣ signB u-tag B h ↔ (touched u).card % 2 = phase B h := by
  have := phase_sign u
  unfold phase
  omega

theorem touched_adjust (B : ZVec) (S : Finset Ax) (e : Bool) : touched (adjust B S e) = S := by
  ext i
  rw [touched_mem,adjust]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    exact iff_of_true (by cases e <;> split <;> decide) hi
  rw [if_neg hi]
  exact iff_of_false (not_not.mpr rfl) hi

theorem cost_options (hi : i ∈ touched u) (p : ℕ) (B : ZVec) :
    changeAt p (B i) (u i) = close p B i ∨ changeAt p (B i) (u i) = far p B i := by
  rw [changeAt,if_neg (touched_mem.mp hi)]
  unfold close far radiusAt
  split <;> omega

theorem cost_adjust (hr : Reduced p B) (hi : i ∈ S) (e : Bool) :
    changeAt p (B i) (adjust B S e i) = if e then far p B i else close p B i := by
  rw [adjust,if_pos hi]
  have := hr i
  unfold close far radiusAt
  cases e <;> split <;> norm_num [changeAt,show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide] <;> omega

theorem degree_touched (p : ℕ) (B : ZVec) (u : Choice) :
    degreeB p B u = ∑ i ∈ touched u, changeAt p (B i) (u i) := by
  rw [degreeB,touched,sum_filter]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : u i = 0
  · rw [hi,if_neg (not_not.mpr rfl),changeAt,if_pos rfl]
  rw [if_pos hi]

theorem degree_adjust (hr : Reduced p B) (S : Finset Ax) (e : Bool) :
    degreeB p B (adjust B S e) = ∑ i ∈ S, if e then far p B i else close p B i := by
  rw [degree_touched,touched_adjust]
  exact sum_congr rfl fun _ hi => cost_adjust hr hi e

theorem degree_lower (p : ℕ) (B : ZVec) (u : Choice) :
    ∑ i ∈ touched u, close p B i ≤ degreeB p B u := by
  rw [degree_touched]
  apply sum_le_sum
  intro i hi
  rcases cost_options hi p B with h₁|h₁
  · exact h₁.ge
  exact (close_far _ _ _).trans h₁.ge

theorem degree_single (p : ℕ) (B : ZVec) (u : Choice) (i : Ax) :
    changeAt p (B i) (u i) ≤ degreeB p B u :=
  single_le_sum (f := fun j => changeAt p (B j) (u j)) (fun _ _ => Nat.zero_le _) (mem_univ _)

def sq (p : ℕ) (B : ZVec) (u : Choice) := Frame.energy B+4*p*degreeB p B u

theorem minimum_step (hr : Reduced p B) (ht : t ≤ 1) (hf : ∀ i, close p B i ≤ b) :
    IsLeast {x | ∃ u, (touched u).card % 2 = t ∧ sq p B u = x}
      (Frame.energy B + 4*p*t*best (close p B) b 1) := by
  constructor
  · obtain ⟨S,hs,he⟩ := best_attained hf (show t ≤ 24 by omega)
    refine ⟨adjust B S false,by rw [touched_adjust,hs];omega,?_⟩
    rw [sq,degree_adjust hr]
    simp only [Bool.false_eq_true,if_false,he]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · simp [best]
    simp
  rintro _ ⟨u,hu,rfl⟩
  unfold sq
  rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
  · simp
  rw [mul_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((best_lower hf (S := touched u) (by omega)).trans (degree_lower _ _ _))) _

end
end Leech24.Comparison
