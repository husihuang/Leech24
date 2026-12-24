import Leech24.DesignPolynomial

/-!
# The all-even monomial identity in Appendix D
-/
namespace Leech24.Design.Monomial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


/-- Ordered compositions of total n, with at most k positive entries. -/
def parts : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | k+1, n => if n = 0 then [[]] else
    (List.range n).flatMap (fun i =>
      (parts k (n-(i+1))).map (fun a => (i+1)::a))

theorem length_bound {a : List ℕ} (hp : ∀ i ∈ a, 0 < i) : a.length ≤ a.sum := by
  induction a with
  | nil => simp
  | cons i a ih =>
    have hi := hp i (by simp)
    have hh := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem parts_complete {n k : ℕ} {a : List ℕ} (hp : ∀ i ∈ a, 0 < i)
    (hs : a.sum = n) (hl : a.length ≤ k) : a ∈ parts k n := by
  induction k generalizing a n with
  | zero =>
    cases a with
    | nil => subst n;simp [parts]
    | cons => simp at hl
  | succ k ih =>
    cases a with
    | nil => subst n;simp [parts]
    | cons i a =>
      have hi := hp i (by simp)
      simp only [List.length_cons] at hl
      simp only [List.sum_cons] at hs
      rw [parts,if_neg (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨i-1,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨a,?_,?_⟩⟩
      · exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) (by omega) (by omega)
      rw [Nat.sub_add_cancel hi]

def oddProduct : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1)*oddProduct n

def firstCount (m : ℕ) := if m ≤ 2 then Nat.choose (24-m) (2-m) else 0

def totalD4 (a : List ℕ) : ℚ :=
  let m := a.length
  4*(firstCount m:ℚ)/2^5 +
  128/8^5*((Nat.choose (24-m) (5-m):ℚ)/Nat.choose (8-m) (5-m)) +
  4096/32^5*((24-m:ℕ)+(a.map (fun i => 9^i)).sum:ℕ)

def uniformD4 (a : List ℕ) : ℚ :=
  196560*((a.map oddProduct).prod:ℚ)/(24*26*28*30*32)

set_option maxHeartbeats 2000000 in
theorem numeric : (parts 5 5).all (fun a => decide (totalD4 a = uniformD4 a)) = true := by
  decide +kernel

/-- The order of the nonzero exponents is arbitrary. A negative lower
binomial index in the first term contributes zero. -/
theorem equation_D4 (a : List ℕ) (hp : ∀ i ∈ a, 0 < i) (hs : a.sum = 5) :
    totalD4 a = uniformD4 a := by
  have he : a ∈ parts 5 5 := parts_complete hp hs ((length_bound hp).trans_eq hs)
  exact of_decide_eq_true (List.all_eq_true.mp numeric a he)

end
end Leech24.Design.Monomial
