import Leech24.MixedBlocks

/-!
# The lower bound by the convex piecewise linear expression in (7)
-/
namespace Leech24.Switch
noncomputable section
open scoped Classical

variable {X : Type*} {A B : Finset X} {k m n z : ℕ} {f : X → ℝ} {u v : ℝ}

def mix (n z k m : ℕ) (u v : ℝ) :=
  C n k * C z m * max 0 (u - (m : ℝ)/k*v)

def Q (n : ℕ) (u v : ℝ) :=
  C n 4 + mix n (24-n) 1 3 u v + mix n (24-n) 2 2 u v + mix n (24-n) 3 1 u v

theorem mix_bound (hd : Disjoint A B) (hkm : k+m = 4) (hk : 0 < k) (hm : 0 < m)
    (ha : ∀ x ∈ A, f x ≤ 1) (hb : ∀ x ∈ B, f x ≤ 0)
    (hu : ∑ x ∈ A, f x = A.card * u) (hu1 : u ≤ 1) (hz : B.card ≤ z)
    (hv : (z : ℝ)*v = 3*((z : ℝ)-B.card) - ∑ x ∈ B, f x) :
    mix A.card z k m u v ≤ (level A B f k).card := by
  unfold mix
  rcases le_total (u - (m : ℝ)/k*v) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    exact Nat.cast_nonneg _
  rw [max_eq_right h]
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkle : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  have hk3 : (k : ℝ)*u ≤ 3 := by nlinarith
  have hle := padded_mean hz hm hk3 (Finset.sum_nonpos hb) hv
  have hupper := block_upper hd hkm ha hb
  rw [block_sum hd hkm hk hm hu] at hupper
  apply le_of_mul_le_mul_left _ hkp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hle (C_nonneg _ _)).trans hupper)
  apply le_of_eq
  field_simp

theorem four_below (A B : Finset X) (ha : ∀ x ∈ A, 0 < f x) :
    C A.card 4 ≤ (level A B f 4).card := by
  have hs : A.powersetCard 4 ⊆ level A B f 4 := by
    intro t ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.powersetCard_mono Finset.subset_union_left ht,?_⟩, ?_⟩
    · exact Finset.sum_pos (fun x hx => ha _ (hs hx)) (Finset.card_pos.mp (by omega))
    · rw [Finset.inter_eq_left.mpr hs,hc]
  unfold C
  rw [← Finset.card_powersetCard]
  exact Nat.cast_le.mpr (Finset.card_le_card hs)

theorem levels_total (A B : Finset X) (f : X → ℝ) :
    ((level A B f 4).card : ℝ) + (level A B f 1).card + (level A B f 2).card +
       (level A B f 3).card ≤ (favorable (A ∪ B) f).card := by
  let s := favorable (A ∪ B) f
  have he := Finset.sum_card_fiberwise_eq_card_filter s {3,2,1,4} (fun t => (t ∩ A).card)
  have hh := he.trans_le (Finset.card_filter_le _ _)
  norm_num only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    not_false_eq_true, or_self] at hh
  have h : (level A B f 4).card + (level A B f 1).card + (level A B f 2).card +
       (level A B f 3).card ≤ (favorable (A ∪ B) f).card := by
    change (level A B f 3).card + ((level A B f 2).card + ((level A B f 1).card +
      (level A B f 4).card)) ≤ (favorable (A ∪ B) f).card at hh
    omega
  exact_mod_cast h

theorem Q_bound (hd : Disjoint A B) (ha : ∀ x ∈ A, 0 < f x)
    (ha' : ∀ x ∈ A, f x ≤ 1) (hb : ∀ x ∈ B, f x ≤ 0)
    (hu : ∑ x ∈ A, f x = A.card * u) (hu1 : u ≤ 1)
    (hz : B.card ≤ 24 - A.card)
    (hv : ((24 - A.card : ℕ) : ℝ)*v = 3*(((24 - A.card : ℕ) : ℝ)-B.card) - ∑ x ∈ B, f x) :
    Q A.card u v ≤ (favorable (A ∪ B) f).card := by
  have h (k m : ℕ) (he : k+m = 4) (hk : 0 < k) (hm : 0 < m) :=
    mix_bound hd he hk hm ha' hb hu hu1 hz hv
  exact le_trans (add_le_add (add_le_add (add_le_add (four_below A B ha)
    (h 1 3 rfl (by decide) (by decide))) (h 2 2 rfl (by decide) (by decide)))
    (h 3 1 rfl (by decide) (by decide))) (levels_total A B f)


end
end Leech24.Switch
