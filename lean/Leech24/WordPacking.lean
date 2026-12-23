import Leech24.ShellResidue

/-!
# Systematic enumeration of the twelve binary information symbols
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def digit (x i : ℕ) : ZMod 2 := if x.testBit i then 1 else 0
def information (t : Fin 4096) : Block := fun i => digit t.val i.val

theorem digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i + digit y i := by
  unfold digit
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem information_injective : Function.Injective information := by
  intro t u h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · have he : digit t.val i = digit u.val i := congrFun h ⟨i,hi⟩
    unfold digit at he
    cases h1 : t.val.testBit i <;> cases h2 : u.val.testBit i <;> first | rfl | simp [h1,h2] at he
  have hh : 4096 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (t.isLt.trans_le hh),Nat.testBit_lt_two_pow (u.isLt.trans_le hh)]

theorem all_information : Function.Bijective information := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨information_injective,by simp [Block,Idx,ZMod.card]⟩

def decoded (x : ℕ) : Word := fun i => digit x i.val

theorem decoded_xor (x y : ℕ) : decoded (x ^^^ y) = decoded x + decoded y :=
  funext (fun _ => digit_xor _ _ _)

def basisRow (i : ℕ) := i % 12
def packedRow (i : ℕ) : ℕ :=
  2^(basisRow i) + 4096*rowBits (Fin.ofNat 12 i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem row_test : ∀ (i : Idx) (j : Ax),
    decoded (packedRow i.val) j = gen (Pi.single i 1) j := by decide +kernel

def generate (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => generate x i ^^^ (if x.testBit i then packedRow i else 0)

theorem generate_spec (x n : ℕ) :
    decoded (generate x n) =
      ∑ i ∈ range n, digit x i • decoded (packedRow i) := by
  induction n with
  | zero =>
    have h : decoded 0 = 0 := by ext i; simp [decoded,digit]
    simpa [generate] using h
  | succ n ih =>
    rw [generate,decoded_xor,ih,sum_range_succ]
    cases he : x.testBit n
    · have h : decoded 0 = 0 := by ext i; simp [decoded,digit]
      simp [digit,he,h]
    simp [digit,he]

theorem packed_word (t : Fin 4096) :
    decoded (generate t.val 12) = gen (information t) := by
  rw [generate_spec,← Fin.sum_univ_eq_sum_range]
  have h (i : Idx) : decoded (packedRow i.val) = gen (Pi.single i 1) :=
    funext (row_test i)
  simp_rw [h,← map_smul]
  rw [← map_sum]
  apply congrArg gen
  ext i
  simp [Pi.single_apply,sum_apply,information]

end
end Leech24.Counting
