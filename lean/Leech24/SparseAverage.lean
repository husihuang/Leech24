import Leech24.ResidualPairs

/-!
# A signed block estimate by grouping identical coordinate characters
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def groupSum (C : BCode) (s : Finset Ax) (p : Ax → Ax → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, if SameBit C i j then p i j else 0

theorem group_swap (C : BCode) (s : Finset Ax) (p : Ax → Ax → ℝ) :
    groupSum C s p = groupSum C s (fun i j => p j i) := by
  unfold groupSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show SameBit C j i ↔ SameBit C i j from ⟨SameBit.symm,SameBit.symm⟩]

theorem group_half (C : BCode) (s : Finset Ax) (t : Ax → ℝ) :
    groupSum C s (fun i j => (t i + t j)/2) = ∑ i ∈ s, multiplicity C s i * t i := by
  let p := fun i (_ : Ax) => t i
  have he : groupSum C s p = ∑ i ∈ s, multiplicity C s i * t i := by
    simp only [groupSum,p,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  have hh : groupSum C s (fun i j => (t i + t j)/2) =
      (groupSum C s p + groupSum C s (fun i j => p j i))/2 := by
    simp only [groupSum,← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> simp [p]
  rw [hh,← group_swap C s p,he]; ring

theorem group_budget (C : BCode) (s : Finset Ax) (p : Ax → Ax → ℝ) (t : Ax → ℝ)
    (ht : ∀ i, 0 ≤ t i) (he : ∀ i ∈ s, ∀ j ∈ s, p i j ≤ (t i + t j)/2)
    {b : ℕ} (hb : ∀ i ∈ s, multiplicity C s i ≤ b) :
    groupSum C s p ≤ b * ∑ i ∈ s, t i := by
  have hu : groupSum C s p ≤ groupSum C s (fun i j => (t i+t j)/2) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    split
    · exact he i hi j hj
    · exact le_rfl
  rw [group_half] at hu
  rw [Finset.mul_sum]
  exact hu.trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i hi)) (ht i))

def spinForm (s : Finset Ax) (p : Ax → Ax → ℝ) (a : Word) :=
  ∑ i ∈ s, ∑ j ∈ s, spin a i * spin a j * p i j

theorem spin_total (C : BCode) (s : Finset Ax) (p : Ax → Ax → ℝ) (a : Word) :
    ∑ c : C, spinForm s p (a+c.val) =
      Nat.card C * groupSum C s (fun i j => spin a i * spin a j * p i j) := by
  unfold spinForm groupSum
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (c : C) : spin (a+c.val) i * spin (a+c.val) j * p i j =
      spin c.val i * spin c.val j * (spin a i * spin a j * p i j) := by
    rw [spin_mul,spin_mul]; ring
  simp_rw [he,← Finset.sum_mul,spin_corr]
  split <;> simp

theorem spin_budget (C : BCode) (s : Finset Ax) (p : Ax → Ax → ℝ) (a : Word) (t : Ax → ℝ)
    (ht : ∀ i, 0 ≤ t i)
    (he : ∀ i ∈ s, ∀ j ∈ s, spin a i * spin a j * p i j ≤ (t i + t j)/2)
    {b : ℕ} (hb : ∀ i ∈ s, multiplicity C s i ≤ b) :
    ∑ c : C, spinForm s p (a+c.val) ≤ (Nat.card C:ℝ) * (b * ∑ i ∈ s, t i) := by
  rw [spin_total]
  exact mul_le_mul_of_nonneg_left (group_budget _ _ _ _ ht he hb) (Nat.cast_nonneg _)

end
end Leech24.Frame
