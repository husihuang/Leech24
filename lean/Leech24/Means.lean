import Leech24.SubsetAverage

/-!
# Exact formulas for two means, including empty groups
-/
namespace Leech24.Switch
noncomputable section
open scoped Classical

variable {X : Type*} {A B : Finset X} {k m n z : ℕ} {f : X → ℝ} {u v : ℝ}

def posGroup (s : Finset X) (f : X → ℝ) := s.filter fun x => 0 < f x

def negGroup (s : Finset X) (f : X → ℝ) := s.filter fun x => ¬ 0 < f x

def nPos (s : Finset X) (f : X → ℝ) := (posGroup s f).card

def meanU (s : Finset X) (f : X → ℝ) := (∑ x ∈ posGroup s f, f x) / nPos s f

def meanV (s : Finset X) (f : X → ℝ) :=
  let z := ((24 - nPos s f : ℕ) : ℝ)
  (3*(z - (negGroup s f).card) - ∑ x ∈ negGroup s f, f x) / z

variable {s : Finset X}

theorem groups (s : Finset X) (f : X → ℝ) :
    Disjoint (posGroup s f) (negGroup s f) ∧ posGroup s f ∪ negGroup s f = s :=
  ⟨Finset.disjoint_filter_filter_neg s s (fun x => 0 < f x), by
    ext x
    simp only [posGroup, negGroup, Finset.mem_union, Finset.mem_filter]
    tauto⟩

theorem nPos_card (s : Finset X) (f : X → ℝ) :
    nPos s f + (negGroup s f).card = s.card :=
  (Finset.card_union_of_disjoint (groups s f).1).symm.trans
    (congrArg Finset.card (groups s f).2)

theorem meanU_sum (s : Finset X) (f : X → ℝ) :
    ∑ x ∈ posGroup s f, f x = (nPos s f : ℝ)*meanU s f := by
  unfold meanU
  by_cases he : nPos s f = 0
  · have h := Finset.card_eq_zero.mp (show (posGroup s f).card = 0 from he)
    simp [he,h]
  · rw [mul_div_cancel₀ _ (by exact_mod_cast he : (nPos s f : ℝ) ≠ 0)]

theorem meanU_bounds {d : ℝ} (hd : 0 ≤ d) (hf : ∀ x ∈ s, f x ≤ d) :
    0 ≤ meanU s f ∧ meanU s f ≤ d := by
  have h₁ : 0 ≤ meanU s f := div_nonneg (Finset.sum_nonneg
    (fun _ hx => (Finset.mem_filter.mp hx).2.le)) (Nat.cast_nonneg _)
  refine ⟨h₁,?_⟩
  by_cases he : nPos s f = 0
  · simpa [meanU,he] using hd
  have h₂ := Finset.sum_le_sum (s := posGroup s f)
    fun x hx => hf x (Finset.mem_filter.mp hx).1
  rw [meanU_sum,Finset.sum_const,nsmul_eq_mul] at h₂
  exact le_of_mul_le_mul_left h₂ (by exact_mod_cast Nat.pos_of_ne_zero he : 0 < (nPos s f : ℝ))

theorem meanV_sum (hs : s.card ≤ 24) (f : X → ℝ) :
    ((24 - nPos s f : ℕ) : ℝ)*meanV s f =
      3*(((24 - nPos s f : ℕ) : ℝ) - (negGroup s f).card) - ∑ x ∈ negGroup s f, f x := by
  dsimp only [meanV]
  by_cases he : 24 - nPos s f = 0
  · have hn := nPos_card s f
    have h := Finset.card_eq_zero.mp (show (negGroup s f).card = 0 by omega)
    simp [he,h]
  · rw [mul_div_cancel₀ _ (by exact_mod_cast he : ((24 - nPos s f : ℕ) : ℝ) ≠ 0)]

theorem meanV_bounds (hs : s.card ≤ 24) (hf : ∀ x ∈ s, -3 ≤ f x) :
    0 ≤ meanV s f ∧ meanV s f ≤ 3 := by
  have h₀ := nPos_card s f
  have h := meanV_sum hs f
  have h₁ := Finset.sum_le_sum (s := negGroup s f) fun x hx => hf x (Finset.mem_filter.mp hx).1
  rw [Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂ : ∑ x ∈ negGroup s f, f x ≤ 0 := Finset.sum_nonpos
    fun _ hx => le_of_not_gt (Finset.mem_filter.mp hx).2
  have h₃ : ((negGroup s f).card : ℝ) ≤ ((24 - nPos s f : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  by_cases he : 24 - nPos s f = 0
  · norm_num [meanV,he]
  have hp : 0 < ((24 - nPos s f : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  exact ⟨le_of_mul_le_mul_left (by linarith) hp, le_of_mul_le_mul_left (by linarith) hp⟩


end
end Leech24.Switch
