import Leech24.ReadSeries
import Leech24.WordBatch

/-!
# Summing verified blocks and reading out the first eight shells
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

def encode (n a b c d e f g h : ℕ) :=
  a*exponent (index n 0) + b*exponent (index n 1) +
  c*exponent (index n 2) + d*exponent (index n 3) +
  e*exponent (index n 4) + f*exponent (index n 5) +
  g*exponent (index n 6) + h*exponent (index n 7)

def Valid (n : ℕ) (C : ZVec) (a len z : ℕ) :=
  batch n 7 C a len % modulus n 7 = z

instance (n : ℕ) (C : ZVec) (a len z : ℕ) : Decidable (Valid n C a len z) := by
  unfold Valid; infer_instance

theorem merge {a len i j z : ℕ} (hp : Valid n C a len i) (hq : Valid n C (a+len) len j)
    (he : (i+j) % modulus n 7 = z) : Valid n C a (len+len) z := by
  unfold Valid at *
  rw [batch_add,Nat.add_mod,hp,hq,he]

theorem read_block [NeZero n] {z : ℕ} (h : Valid n C 0 4096 z)
    (hn : 7 ≤ n) (hk : k ≤ 7) :
    (sphere n C k).ncard = extract n k z := by
  rw [← extract_eq C hk hn,← extract_mod n hk,evaluation]
  unfold Valid at h
  rw [h]

end
end Leech24.Counting
