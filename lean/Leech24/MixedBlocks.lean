import Leech24.SubsetAverage
import Mathlib.Data.Finset.Prod

/-!
# Counting favorable mixed four-subsets by the number of lower entries
-/
namespace Leech24.Switch
noncomputable section
open scoped Classical

variable {X : Type*} {A B : Finset X} {k m n z : ℕ} {f : X → ℝ} {u v : ℝ}

def favorable (s : Finset X) (f : X → ℝ) :=
  (s.powersetCard 4).filter fun t => 0 < ∑ x ∈ t, f x

def level (A B : Finset X) (f : X → ℝ) (k : ℕ) :=
  (favorable (A ∪ B) f).filter fun s => (s ∩ A).card = k

def blocks (A B : Finset X) (k m : ℕ) := (A.powersetCard k) ×ˢ (B.powersetCard m)

def merge (p : Finset X × Finset X) := p.1 ∪ p.2

theorem block_data (hd : Disjoint A B) (hkm : k+m = 4)
    {p : Finset X × Finset X} (hp : p ∈ blocks A B k m) :
    Disjoint p.1 p.2 ∧ merge p ∈ (A ∪ B).powersetCard 4 ∧
      merge p ∩ A = p.1 ∧ merge p ∩ B = p.2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  obtain ⟨hu,hk⟩ := Finset.mem_powersetCard.mp ha
  obtain ⟨hv,hm⟩ := Finset.mem_powersetCard.mp hb
  have h := Disjoint.mono hu hv hd
  refine ⟨h,Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hu hv,?_⟩,?_,?_⟩
  · rw [merge, Finset.card_union_of_disjoint h,hk,hm,hkm]
  · ext x
    simp only [merge,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨he,hx⟩ => he.resolve_right (fun hb' => Finset.disjoint_left.mp hd hx (hv hb')),
      fun he => ⟨Or.inl he,hu he⟩⟩
  · ext x
    simp only [merge,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨he,hx⟩ => he.resolve_left (fun ha' => Finset.disjoint_left.mp hd (hu ha') hx),
      fun he => ⟨Or.inr he,hv he⟩⟩

theorem favorable_blocks (hd : Disjoint A B) (hkm : k+m = 4) (f : X → ℝ) :
    ((blocks A B k m).filter fun p => 0 < ∑ x ∈ merge p, f x).card ≤
      (level A B f k).card := by
  refine Finset.card_le_card_of_injOn merge ?_ ?_
  · intro p hp
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,h₁,h₂,_⟩ := block_data hd hkm he
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₁,hs⟩,?_⟩
    rw [h₂]
    exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp he).1).2
  · intro p hp q hq he
    obtain ⟨_,_,pa,pb⟩ := block_data hd hkm (Finset.mem_filter.mp hp).1
    obtain ⟨_,_,qa,qb⟩ := block_data hd hkm (Finset.mem_filter.mp hq).1
    exact Prod.ext (by rw [← pa,← qa,he]) (by rw [← pb,← qb,he])

theorem block_upper (hd : Disjoint A B) (hkm : k+m = 4)
    (ha : ∀ x ∈ A, f x ≤ 1) (hb : ∀ x ∈ B, f x ≤ 0) :
    ∑ p ∈ blocks A B k m, ∑ x ∈ merge p, f x ≤
      (k : ℝ) * (level A B f k).card := by
  let ok (p : Finset X × Finset X) := 0 < ∑ x ∈ merge p, f x
  calc
    _ ≤ ∑ p ∈ blocks A B k m, if ok p then (k : ℝ) else 0 := by
      refine Finset.sum_le_sum fun p hp => ?_
      split
      · obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
        obtain ⟨hu,hk⟩ := Finset.mem_powersetCard.mp h₁
        obtain ⟨hv,_⟩ := Finset.mem_powersetCard.mp h₂
        rw [merge,Finset.sum_union (Disjoint.mono hu hv hd)]
        have hx := Finset.sum_le_sum (s := p.1) fun x hx => ha x (hu hx)
        rw [Finset.sum_const, nsmul_eq_mul, hk, mul_one] at hx
        exact add_le_of_le_of_nonpos hx (Finset.sum_nonpos fun x hx => hb x (hv hx))
      · exact le_of_not_gt (by assumption)
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (favorable_blocks hd hkm f))
        (Nat.cast_nonneg _)

theorem block_sum (hd : Disjoint A B) (hkm : k+m = 4) (hk : 0 < k) (hm : 0 < m)
    (hu : ∑ x ∈ A, f x = A.card * u) :
    ∑ p ∈ blocks A B k m, ∑ x ∈ merge p, f x =
      C A.card k * (C B.card m * ((k : ℝ)*u) + C (B.card-1) (m-1) * ∑ x ∈ B, f x) := by
  have he (p) (hp : p ∈ blocks A B k m) :
      ∑ x ∈ merge p, f x = ∑ x ∈ p.1, f x + ∑ x ∈ p.2, f x :=
    Finset.sum_union (block_data hd hkm hp).1
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, blocks, Finset.sum_product,
    Finset.sum_product_right]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, ← Finset.mul_sum,
    sum_subsets _ _ hk, sum_subsets _ _ hm, hu]
  have hmul := C_mul A.card hk
  unfold C at *
  rw [← mul_assoc _ (A.card : ℝ),hmul]
  ring


end
end Leech24.Switch
