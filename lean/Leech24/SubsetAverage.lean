import Leech24.Geometry
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Subset averages and the effect of padding

Dummy entries need not be adjoined to the underlying type. The
Pascal identity bounds the number of new selections, and their
possible positive contribution is absorbed by the padding cost.
-/
namespace Leech24.Switch
noncomputable section
open scoped Classical

variable {X : Type*} {A B : Finset X} {k m n z : ℕ} {f : X → ℝ} {u v : ℝ}

def C (n k : ℕ) : ℝ := (n.choose k : ℝ)

theorem C_nonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

theorem C_mono (h : n ≤ z) (k : ℕ) : C n k ≤ C z k :=
  Nat.cast_le.mpr (Nat.choose_le_choose _ h)

theorem C_mul (n : ℕ) (hk : 0 < k) : C (n-1) (k-1) * n = C n k * k := by
  unfold C
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt hk]
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one, mul_comm]
      exact_mod_cast Nat.succ_mul_choose_eq n k

theorem C_diff (h : n ≤ z) (hm : 0 < m) :
    C z m - C n m ≤ ((z : ℝ)-n)*C (z-1) (m-1) := by
  induction z, h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    have hp : C (z+1) m = C z (m-1) + C z m := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      unfold C
      rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
    have hnm : (n : ℝ) ≤ z := by exact_mod_cast h
    have hle := mul_le_mul_of_nonneg_left (C_mono (Nat.sub_le z 1) (m-1)) (sub_nonneg.mpr hnm)
    rw [hp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith

theorem marked_count {x : X} (hx : x ∈ A) (hk : 0 < k) :
    ((A.powersetCard k).filter (fun s => x ∈ s)).card = (A.card-1).choose (k-1) := by
  rw [← Finset.card_erase_of_mem hx, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ => s.erase x) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs',hxs⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hs'
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hsub,
      by rw [Finset.card_erase_of_mem hxs,hc]⟩
  · intro s hs t ht he
    change s.erase x = t.erase x at he
    rw [← Finset.insert_erase (Finset.mem_filter.mp hs).2, he,
      Finset.insert_erase (Finset.mem_filter.mp ht).2]
  · intro t ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨hsub,hnot⟩ := Finset.subset_erase.mp hs
    exact ⟨insert x t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hx hsub,by rw [Finset.card_insert_of_notMem hnot,hc]; omega⟩,
      Finset.mem_insert_self _ _⟩, Finset.erase_insert hnot⟩

theorem sum_subsets (A : Finset X) (f : X → ℝ) (hk : 0 < k) :
    ∑ s ∈ A.powersetCard k, ∑ x ∈ s, f x = C (A.card-1) (k-1) * ∑ x ∈ A, f x := by
  have he (s : Finset X) (hs : s ∈ A.powersetCard k) :
      ∑ x ∈ s, f x = ∑ x ∈ A, if x ∈ s then f x else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hs).1]
  rw [Finset.sum_congr rfl he, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, marked_count hx hk]
  rfl

theorem padded_mean (h : n ≤ z) (hm : 0 < m)
    {a b : ℝ} (ha : a ≤ 3) (hb : b ≤ 0) (hv : (z : ℝ) * v = 3*((z : ℝ)-n)-b) :
    C z m * (a - m*v) ≤ C n m * a + C (n-1) (m-1) * b := by
  have hl := mul_le_mul_of_nonneg_right (C_diff h hm) (by norm_num : (0 : ℝ) ≤ 3)
  have hu := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (C_mono h m))
  have hb' := mul_le_mul_of_nonpos_right (C_mono (Nat.sub_le_sub_right h 1) (m-1)) hb
  have he : C z m * (m*v) = C (z-1) (m-1) * (3*((z : ℝ)-n)-b) := by
    rw [← hv, ← mul_assoc, ← C_mul _ hm, mul_assoc]
  rw [mul_sub,he]
  linarith


end
end Leech24.Switch
