import Leech24.ParityProduct

/-!
# The exponent representing a given radius and the allowable truncation
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

variable {R : ZVec} {D a L t : ℕ}

def index (n k : ℕ) := 2*(n+k)
def start (n : ℕ) (R : ZVec) := floorSq n R / (8*n)

def retain (n K : ℕ) (R : ZVec) : Prop :=
  floorSq n R % (8*n) = 0 ∧ start n R ≤ index n K

instance (n K : ℕ) (R : ZVec) : Decidable (retain n K R) := by unfold retain; infer_instance

theorem divide_iff (hD : 0 < D) :
    a + D*t = D*L ↔ a%D = 0 ∧ a/D+t = L := by
  constructor
  · intro h
    have he : a%D = 0 := by
      have ht := congrArg (· % D) h
      simpa using ht
    have ha := Nat.div_add_mod a D
    rw [he,add_zero] at ha
    refine ⟨he,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [mul_add,ha,h]
  rintro ⟨he,rfl⟩
  rw [mul_add]
  have ha := Nat.div_add_mod a D
  rw [he,add_zero] at ha
  rw [ha]

theorem at_index (hn : 0 < n) (hk : k ≤ K) (R : ZVec) (p : Choice) :
    value n R (translate n R p) = 16*(n:ℤ)*(n+k) ↔
      retain n K R ∧ good n (index n K - start n R) R p ∧
        start n R + cost n R p = index n k := by
  rw [value_eq hn,show 16*(n:ℤ)*(n+k) = (8:ℤ)*n*index n k by
    unfold index; push_cast; ring]
  norm_cast
  rw [divide_iff (by omega : 0 < 8*n)]
  change _ ∧ start n R + cost n R p = _ ↔ _
  constructor
  · rintro ⟨he,ht⟩
    have hl : index n k ≤ index n K := by unfold index; omega
    refine ⟨⟨he,by omega⟩,fun i => ?_,ht⟩
    have hx : extra n (R i) (p i) ≤ cost n R p :=
      single_le_sum (f := fun i => extra n (R i) (p i))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  exact fun h => ⟨h.1.1,h.2.2⟩

def included (n K : ℕ) (C : ZVec) (u : Input) :=
  retain n K (vector n C u.1) ∧
    2 ∣ tot (shifts n C u) - flag u.1 ∧
    good n (index n K - start n (vector n C u.1)) (vector n C u.1) u.2

def degree (n : ℕ) (C : ZVec) (u : Input) :=
  start n (vector n C u.1) + cost n (vector n C u.1) u.2

instance (n K : ℕ) (C : ZVec) (u : Input) : Decidable (included n K C u) := by
  unfold included; infer_instance

theorem permute {a b c d : Prop} : (a ∧ b ∧ c ∧ d) ↔ (b ∧ a ∧ c) ∧ d := by tauto

theorem test_iff (hn : 0 < n) (hk : k ≤ K) (C : ZVec) (u : Input) :
    Test n C k u ↔ included n K C u ∧ degree n C u = index n k := by
  unfold Test shifts
  rw [at_index hn hk]
  exact permute

end
end Leech24.Counting
