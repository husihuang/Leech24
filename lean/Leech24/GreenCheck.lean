import Leech24.CycleMove

/-!
# Integer identities for the inverse of the cycle Laplacian on constants’ complement
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


def Family (r n : ℕ) := (r = 4 ∧ n = 7) ∨ (r = 3 ∧ n = 9) ∨ (r = 1 ∧ n = 25)

def numerator (j : Fin n) : ℤ :=
  (n:ℤ)^2 - 1 - 6*(j.val:ℤ)*(n-j.val : ℤ)
def absSum (n : ℕ) : ℤ := if n=7 then 144 else if n=9 then 288 else 6048
def sqSum (n : ℕ) : ℤ := if n=7 then 4032 else if n=9 then 13248 else 1984320

def Test (n : ℕ) [NeZero n] :=
  (∑ i : Fin n, numerator i) = 0 ∧
  (∑ i : Fin n, |numerator i|) = absSum n ∧
  (∑ i : Fin n, numerator i ^ 2) = sqSum n ∧
  (∀ j : Fin n, numerator (-j) = numerator j) ∧
  (∀ j : Fin n, 2 * numerator j - numerator (j-1) - numerator (j+1) =
    (if j=0 then 12*(n:ℤ) else 0) - 12) ∧
  (∀ j : Fin n, Cycles.edge 0 j ^ 2 = (if j=0 then 6 else 0) - Cycles.edge 0 j)

instance (n : ℕ) [NeZero n] : Decidable (Test n) := by unfold Test; infer_instance

theorem test7 : Test 7 := by decide +kernel
theorem test9 : Test 9 := by decide +kernel
theorem test25 : Test 25 := by decide +kernel

theorem Family.check (h : Family r n) : Test n := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact test7
  · exact test9
  exact test25

theorem Family.dim (h : Family r n) : (r:ℝ)*n = 24+r := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

def green (i j : Fin n) : ℝ := (numerator (i-j) : ℝ) / (12*n)
def rowBound (n : ℕ) : ℝ := (absSum n : ℝ) / (12*n)
def rowSquare (n : ℕ) : ℝ := (sqSum n : ℝ) / (12*n)^2

theorem green_diag (i : Fin n) : green i i = ((n:ℝ)^2-1)/(12*n) := by
  simp [green,numerator]

theorem Family.sym (h : Family r n) (i j : Fin n) : green i j = green j i := by
  rw [green,green,← neg_sub j i,h.check.2.2.2.1]

end
end Leech24.ExteriorBounds
