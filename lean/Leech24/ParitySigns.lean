import Leech24.HalfMetric

/-!
# Averaging signs with a prescribed parity, by induction down to three coordinates
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def signSum (f : Ax → V) (s t : Finset Ax) :=
  (∑ i ∈ s, f i) - ((∑ i ∈ t, f i) + (∑ i ∈ t, f i))

variable {f : Ax → V} {s : Finset Ax} {m : ℤ} {b : V} {r : ℝ}

def SignLower (f : Ax → V) (s : Finset Ax) (b : V) (m : ℤ) (r : ℝ) :=
  ∀ t ⊆ s, 2 ∣ (t.card:ℤ) - m → r ≤ q (b + signSum f s t)

theorem SignLower.pair {j k : Ax} (hj : j ≠ k) (h : SignLower f {j,k} b m r) :
    r ≤ q b + q (if 2 ∣ m then f j + f k else f j - f k) := by
  split
  next he =>
    have h₁ := h ∅ (Finset.empty_subset _) (by simp; omega)
    have h₂ := h {j,k} (Finset.Subset.refl _) (by simp [hj]; omega)
    simp only [signSum,Finset.sum_empty,Finset.sum_pair hj,add_zero,sub_zero] at h₁ h₂
    rw [show (f j+f k)-(f j+f k+(f j+f k)) = -(f j+f k) by abel,← sub_eq_add_neg] at h₂
    linarith [q_parallelogram b (f j+f k)]
  next he =>
    have h₁ := h {k} (by simp) (by simp; omega)
    have h₂ := h {j} (by simp) (by simp; omega)
    simp only [signSum,Finset.sum_singleton,Finset.sum_pair hj] at h₁ h₂
    rw [show f j+f k-(f k+f k) = f j-f k by abel] at h₁
    rw [show f j+f k-(f j+f j) = -(f j-f k) by abel,← sub_eq_add_neg] at h₂
    linarith [q_parallelogram b (f j-f k)]

omit [InnerProductSpace ℝ V] in
theorem SignLower.split {i : Ax} (hi : i ∉ s) (h : SignLower f (insert i s) b m r) :
    SignLower f s (b+f i) m r ∧ SignLower f s (b-f i) (m-1) r := by
  constructor
  · intro t ht he
    have hv := h t (ht.trans (Finset.subset_insert _ _)) he
    simpa only [signSum,Finset.sum_insert hi,add_assoc,add_sub_assoc] using hv
  · intro t ht he
    have ht' : i ∉ t := fun hx => hi (ht hx)
    have hv := h (insert i t) (Finset.insert_subset_insert i ht)
      (by rw [Finset.card_insert_of_notMem ht',Nat.cast_add,Nat.cast_one]; omega)
    unfold signSum at *
    rw [Finset.sum_insert hi,Finset.sum_insert ht'] at hv
    convert hv using 2
    abel

theorem SignLower.triple {i j k : Ax} (hi : i ∉ ({j,k} : Finset Ax)) (hj : j ≠ k)
    (h : SignLower f {i,j,k} b m r) :
    r ≤ q b + ∑ l ∈ ({i,j,k} : Finset Ax), q (f l) := by
  rw [Finset.sum_insert hi,Finset.sum_pair hj]
  have h₁ := (h.split hi).1.pair hj
  have h₂ := (h.split hi).2.pair hj
  have h₃ := q_parallelogram b (f i)
  have h₄ := q_parallelogram (f j) (f k)
  by_cases hm : 2 ∣ m
  · rw [if_pos hm] at h₁
    rw [if_neg (by omega : ¬ 2 ∣ m-1)] at h₂
    linarith
  · rw [if_neg hm] at h₁
    rw [if_pos (by omega : 2 ∣ m-1)] at h₂
    linarith

theorem SignLower.mean (hs : 3 ≤ s.card) (h : SignLower f s b m r) :
    r ≤ q b + ∑ i ∈ s, q (f i) := by
  induction s using Finset.induction_on generalizing b m with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases hc : (insert i s).card = 3
    · obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hc
      rw [he] at h ⊢
      exact h.triple (by simp [hxy,hxz]) hyz
    rw [Finset.card_insert_of_notMem hi] at hs hc
    have hl : 3 ≤ s.card := by omega
    rw [Finset.sum_insert hi]
    linarith [ih hl (h.split hi).1,ih hl (h.split hi).2,q_parallelogram b (f i)]

end
end Leech24.Frame
