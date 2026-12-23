import Leech24.BlockTest

/-!
# A rank test from a nonnegative squared quadratic
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}

def poly (a b c : ℝ) (m : ℕ → ℝ) :=
  a^2*m 0 + (2*a*b)*m 1 + (b^2+2*a*c)*m 2 + (2*b*c)*m 3 + c^2*m 4

def admitted (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) :=
  ∀ z ∈ shell4, 0 ≤ 1 + quad b d (unitPt z)

theorem weighted_positive (h : admitted b d) (s : Finset Ax) (a l c : ℝ) :
    0 ≤ poly a l c (weighted b d s) := by
  have hh : 0 ≤ avg (fun x =>
      (1+quad b d x) * (a+l*Z b s x+c*Z b s x^2)^2) :=
    avg_nonneg fun z hz => mul_nonneg (h z hz) (sq_nonneg _)
  refine hh.trans_eq ?_
  unfold poly weighted
  rw [← avg_mul,← avg_mul,← avg_mul,← avg_mul,← avg_mul,
    ← avg_add,← avg_add,← avg_add,← avg_add]
  exact avg_congr fun x => by ring

theorem poly_bound (h : admitted b d) (hd : ∑ i, d i = 0)
    (hs : s.Nonempty) (a l c : ℝ) :
    0 ≤ poly a l c (betaM s.card) + poly a l c (coeff s.card) * (∑ i ∈ s, d i) := by
  have he := weighted_positive h s a l c
  unfold poly at he ⊢
  rw [weighted_eq b hd hs (by decide : 0 ≤ 4),weighted_eq b hd hs (by decide : 1 ≤ 4),
    weighted_eq b hd hs (by decide : 2 ≤ 4),weighted_eq b hd hs (by decide : 3 ≤ 4),
    weighted_eq b hd hs (by decide : 4 ≤ 4)] at he
  exact he.trans_eq (by ring)

def cutoff (n : ℕ) : ℝ :=
  if n = 1 then 34.4 else min 34.6 (min (45 - 1.5*n) (3.3*(24-n)))

def Trial (n : ℕ) (a l c : ℝ) :=
  poly a l c (coeff n) < 0 ∧ poly a l c (betaM n) + poly a l c (coeff n)*cutoff n < 0

theorem bound_trial (h : admitted b d) (hd : ∑ i, d i = 0) (hs : s.Nonempty)
    {a l c : ℝ} (ht : Trial s.card a l c) :
    ∑ i ∈ s, d i < cutoff s.card := by
  by_contra! hn
  have hu := mul_le_mul_of_nonpos_left hn ht.1.le
  linarith only [hu,ht.2,poly_bound h hd hs a l c]

end
end Leech24.Rigidity
