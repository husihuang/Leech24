import Leech24.ShellAddress

/-!
# The parity character and the three terms of a coordinate polynomial
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

variable {R : ZVec} {p : Choice} {D : ℕ}

def radix : ℕ := 2^56
def exponent (d : ℕ) : ℕ := 1 <<< (56*d)

theorem exp_eq (d : ℕ) : exponent d = radix ^ d := by
  rw [exponent,Nat.shiftLeft_eq,mul_comm,radix,← pow_mul,mul_one]

def character (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

theorem char_add (x y : ℤ) :
    character (x+y) = character x * character y := by
  unfold character
  split_ifs <;> omega

theorem char_sub (x y : ℤ) :
    character (x-y) = character y * character x := by
  unfold character
  split_ifs <;> omega

theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,char_add,ih]

def mono (D d : ℕ) : ℤ := if d ≤ D then exponent d else 0

def unsigned (n D : ℕ) (r : ℤ) : ℤ :=
  1 + mono D (2*(n:ℤ)+remainder n r).toNat + mono D (2*(n:ℤ)-remainder n r).toNat

def signed (n D : ℕ) (r : ℤ) : ℤ :=
  character (lift₀ n r) * (1 - mono D (2*(n:ℤ)+remainder n r).toNat -
    mono D (2*(n:ℤ)-remainder n r).toNat)

theorem unsigned_coord (n D : ℕ) (r : ℤ) :
    unsigned n D r = ∑ j, mono D (extra n r j) := by
  rw [Fin.sum_univ_three]
  have h : mono D 0 = 1 := by simp [mono,exp_eq]
  norm_num [unsigned,extra,h,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

theorem signed_coord (n D : ℕ) (r : ℤ) :
    signed n D r = ∑ j,
      character (lift₀ n r + move j) * mono D (extra n r j) := by
  rw [Fin.sum_univ_three]
  have h : mono D 0 = 1 := by simp [mono,exp_eq]
  simp only [char_add]
  norm_num [signed,move,extra,h,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show character 0 = 1 from rfl,
    show character 1 = -1 from rfl,show character (-1) = -1 from rfl]
  ring

end
end Leech24.Counting
