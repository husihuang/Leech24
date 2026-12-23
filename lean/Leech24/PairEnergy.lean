import Leech24.MarkList

/-!
# Converting the Green energy to an unordered sum over pairs of occurrences
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}

def separation (i j : Fin n) : ℕ :=
  (j-i).val * (n-(j-i).val)

def lineCost (p : Fin k → Fin n) : ℕ :=
  ∑ s, ∑ t, if s<t then ((p t).val - (p s).val) * (n - ((p t).val - (p s).val)) else 0

theorem separation_comm (hf : Family r n) : ∀ i j : Fin n,
    separation i j = separation j i := by
  intro i j
  have h := hf.check.2.2.2.1 (j-i)
  rw [neg_sub] at h
  unfold ExteriorBounds.numerator at h
  have he : ((j-i).val:ℤ)*(n-(j-i).val:ℤ) = ((i-j).val:ℤ)*(n-(i-j).val:ℤ) := by
    linarith only [h]
  unfold separation
  zify [show (i-j).val ≤ n from (i-j).isLt.le,show (j-i).val ≤ n from (j-i).isLt.le]
  exact he

theorem twice_cost (hf : Family r n) {p : Fin k → Fin n} (hp : Monotone p) :
    ∑ s, ∑ t, separation (p s) (p t) = 2 * lineCost p := by
  let g (s t : Fin k) : ℕ :=
    if s<t then ((p t).val-(p s).val) * (n-((p t).val-(p s).val)) else 0
  have hh (s t : Fin k) : separation (p s) (p t) = g s t + g t s := by
    rcases lt_trichotomy s t with h|h|h
    · simp [g,h,not_lt.mpr h.le,separation,Fin.sub_val_of_le (hp h.le)]
    · subst t; simp [g,separation]
    rw [separation_comm hf]
    simp [g,h,not_lt.mpr h.le,separation,Fin.sub_val_of_le (hp h.le)]
  simp only [hh,sum_add_distrib,two_mul]
  rw [sum_comm (f := fun s t => g t s)]
  rfl

theorem sep_hist (hf : Family r n) {p : Fin k → Fin n} (hp : Monotone p) :
    ∑ i, ∑ j, (hist p i:ℝ)*hist p j*((i-j).val:ℝ)*(n-(i-j).val:ℝ) = 2 * (lineCost p:ℝ) := by
  have he : ∀ i j : Fin n, ((i-j).val:ℝ)*(n-(i-j).val:ℝ) = (separation i j:ℝ) := by
    intro i j
    rw [separation_comm hf,separation,Nat.cast_mul,Nat.cast_sub (i-j).isLt.le]
  have hh := congrArg (fun x : ℕ => (x:ℝ)) (twice_cost hf hp)
  push_cast at hh
  simp only [mul_assoc,he,← mul_sum,hist_sum p (A := ℝ),hh]

end
end Leech24.Intrusion
