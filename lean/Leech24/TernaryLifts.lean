import Leech24.ReadSeries
import Leech24.LiftCounts

/-!
# All three coordinates of the order-three and order-seven enumerator
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

def family (p : ℕ) := p = 3 ∨ p = 7
def base (b : ZVec) : ZVec := fun i => -2*b i
def shiftNum (p : ℕ) (b z : ZVec) : ZVec := b - (2*(p:ℤ)) • z
def tag (b : ZVec) (h : ℤ) := (tot b-2*h)/2

def lifts (p : ℕ) (b : ZVec) (h : ℤ) (s : ℕ) : Set ZVec :=
  {a | (∀ i, 2*(p:ℤ) ∣ a i - b i) ∧ 4 ∣ tot a - 2*h ∧ Frame.energy a = s}

theorem pos (hp : family p) : 0 < p := by unfold family at hp; omega

theorem small (hp : family p) : Frame.Small p := by
  rcases hp with rfl|rfl <;> simp [Frame.Small]

theorem shift_at (p : ℕ) (b z : ZVec) (i : Ax) :
    shiftNum p b z i = b i - 2*(p:ℤ)*z i := by
  rw [shiftNum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem shift_inj (hp : family p) (b : ZVec) : Function.Injective (shiftNum p b) := by
  intro z w he
  funext i
  have ht := congrFun he i
  rw [shift_at,shift_at] at ht
  exact mul_left_cancel₀ (show 2*(p:ℤ) ≠ 0 from by have := pos hp; omega) (sub_right_inj.mp ht)

theorem shift_rep (p : ℕ) (b a : ZVec) :
    (∀ i, 2*(p:ℤ) ∣ a i - b i) ↔ ∃ z, shiftNum p b z = a := by
  constructor
  · intro hh
    choose z hz using hh
    refine ⟨-z,funext fun i => ?_⟩
    rw [shift_at,Pi.neg_apply,mul_neg,← hz]
    abel
  rintro ⟨z,rfl⟩ i
  exact ⟨-z i,by rw [shift_at]; ring⟩

theorem shift_congruence (hp : family p) (hb : 2 ∣ tot b) (h : ℤ) (z : ZVec) :
    4 ∣ tot (shiftNum p b z) - 2*h ↔ 2 ∣ tot z - tag b h := by
  rw [shiftNum,map_sub,map_zsmul,smul_eq_mul,tag]
  rcases hp with rfl|rfl <;> norm_num <;> omega

theorem shift_value (p : ℕ) (b z : ZVec) :
    value p (base b) z = 4*(Frame.energy (shiftNum p b z):ℤ) := by
  rw [energy_int,normNum_eq,mul_sum,value]
  exact sum_congr rfl fun i _ => by rw [centered,base,shift_at]; ring

theorem complete (hp : family p) (hs : s ≤ cutoff p) (he : Frame.energy (shiftNum p b z) = s) :
    ∃ u, translate p (base b) u = z := by
  have hill (i : Ax) : ∃ j, z i = lift₀ p (base b i) + move j := by
    apply three_options (pos hp)
    have ht : centered p (base b i) (z i) ^ 2 ≤ value p (base b) z :=
      single_le_sum (f := fun i => centered p (base b i) (z i)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [shift_value,he] at ht
    refine ht.trans_lt ?_
    rcases hp with rfl|rfl <;> norm_num [cutoff] at hs ⊢ <;> omega
  choose u hu using hill
  exact ⟨u,funext fun i => (hu i).symm⟩

end
end Leech24.Ternary
