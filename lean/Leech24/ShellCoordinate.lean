import Leech24.ShellResidue

/-!
# Integer squared lengths and the complete box of coordinate choices
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def raw (n : ℕ) (C : ZVec) (b : ℤ) (c : Word) : ZVec :=
  fun i => (n:ℤ)*(2*bits c i+b) - C i

def translate (n : ℕ) (R : ZVec) (p : Choice) : ZVec :=
  fun i => lift₀ n (R i) + move (p i)

def value (n : ℕ) (R z : ZVec) := ∑ i, centered n (R i) (z i) ^ 2
def floorSq (n : ℕ) (R : ZVec) : ℕ := ∑ i, (remainder n (R i) ^ 2).toNat
def cost (n : ℕ) (R : ZVec) (p : Choice) := ∑ i, extra n (R i) (p i)

theorem value_eq (hn : 0 < n) (R : ZVec) (p : Choice) :
    value n R (translate n R p) = floorSq n R + 8*(n:ℤ)*cost n R p := by
  simp only [value,cost,floorSq,translate,translate_sq hn,sum_add_distrib,
    Nat.cast_sum,Int.toNat_of_nonneg (sq_nonneg _),mul_sum]

theorem shift_unique (n : ℕ) (R : ZVec) : Function.Injective (translate n R) := by
  intro p s he
  exact funext fun i => move_inj (add_left_cancel (congrFun he i))

theorem shift_complete (hn : 0 < n) (R z : ZVec) (hK : k ≤ n)
    (hv : value n R z = 16*(n:ℤ)*(n+k)) :
    ∃ p : Choice, translate n R p = z := by
  have h (i : Ax) : ∃ j, z i = lift₀ n (R i) + move j := by
    apply three_options hn
    have he : centered n (R i) (z i) ^ 2 ≤ value n R z :=
      single_le_sum (f := fun i => centered n (R i) (z i) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    have ht := mul_le_mul_of_nonneg_left (show (k:ℤ) ≤ n by exact_mod_cast hK)
      (Nat.cast_nonneg n : (0:ℤ) ≤ n)
    linarith only [he,hv,ht,pow_pos (by exact_mod_cast hn : 0 < (n:ℤ)) 2]
  choose p hp using h
  exact ⟨p,funext fun i => (hp i).symm⟩

theorem radius_iff [NeZero n] (C : ZVec) (b : ℤ) (c : Word) (z : ZVec) (k : ℕ) :
    q (leechPoint b c z - ctr n C) = sqRadius n k ↔
    value n (raw n C b c) z = 16*(n:ℤ)*(n+k) := by
  let v := leechNum b c z
  have he (i : Ax) : Cycles.offset n C v i = centered n (raw n C b c i) (z i) := by
    change n • (leechNum b c z i) - C i = _
    rw [nsmul_eq_mul,leechNum_at,raw,centered]
    ring
  change q (relative n C v) = sqRadius n k ↔ _
  rw [q,← real_inner_self_eq_norm_sq,relative_inner]
  have hv : dot (Cycles.offset n C v) (Cycles.offset n C v) = value n (raw n C b c) z := by
    simp only [dot,value,he,sq]
  rw [hv,sqRadius]
  have hh : (value n (raw n C b c) z:ℝ) = 16*(n:ℝ)*(n+k) ↔
      value n (raw n C b c) z = 16*(n:ℤ)*(n+k) := by norm_cast
  rw [← hh]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  constructor <;> intro h <;> linarith only [h]

end
end Leech24.Counting
