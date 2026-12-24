import Leech24.GlueTest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completeness of the two finite address tests
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}

abbrev Addr := OuterKey × InnerKey

def Chosen (e : Bool) (k : Addr) :=
  baseTest e k.1 ∧ eligible (zs k.1) (aTag k.1) (bTag k.1) k.2

instance (e : Bool) (k : Addr) : Decidable (Chosen e k) := by unfold Chosen; infer_instance

def atAddress (e : Bool) (k : Addr) :=
  if baseTest e k.1 then charge e (zs k.1) (aTag k.1) (bTag k.1) k.2 else 0

theorem sum_five (f : Key → ℕ) : ∑ i, f i = smallSum f := by
  simp only [Key,Fin.sum_univ_succ,smallSum]
  simp only [← add_assoc]
  rfl

theorem sum_inner (f : InnerKey → ℕ) : ∑ u, f u = sumY f := by
  simp only [Fintype.sum_prod_type,sum_five,sumY]

theorem sum_outer (f : OuterKey → ℕ) : ∑ v, f v = sumZ f := by
  simp only [Fintype.sum_prod_type,sum_five,sumZ]

theorem sum_at (e : Bool) : ∑ k : Addr, atAddress e k = wanted e := by
  rw [Fintype.sum_prod_type,← totals,total,← sum_outer]
  apply sum_congr rfl
  intro v _
  by_cases hv : baseTest e v
  · simp only [atAddress,if_pos hv,sum_inner]
    exact checked (known e v hv)
  simp [atAddress,hv]

private theorem one_le_total {α : Type} [Fintype α] (f : α → ℕ) (i : α) :
    f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem addr_safe {k : Addr} (h : Chosen e k) :
    safe (deformed e (zs k.1) (yd (bTag k.1) k.2) (ys (bTag k.1) k.2)) := by
  have ht : atAddress e k ≤ wanted e := by
    rw [← sum_at]
    exact one_le_total (atAddress e) k
  by_contra hn
  rw [atAddress,if_pos h.1,charge,if_pos h.2,if_neg hn] at ht
  cases e <;> norm_num [wanted] at ht

theorem counted {X : Type} [Fintype X] (f : X → ℕ) (p : X → Prop) [DecidablePred p]
    (he : ∀ k, f k = if p k then 1 else 0) :
    {k | p k}.ncard = ∑ k, f k := by
  have hs : {k | p k} = (↑(univ.filter p) : Set X) := by ext; simp
  rw [hs,Set.ncard_coe_finset]
  simp only [he,sum_boole,Nat.cast_id]

theorem count_addresses (e : Bool) : {k | Chosen e k}.ncard = wanted e := by
  have he (k : Addr) : atAddress e k = if Chosen e k then 1 else 0 := by
    unfold atAddress charge
    by_cases hk : Chosen e k
    · rw [if_pos hk.1,if_pos hk.2,if_pos (addr_safe hk),if_pos hk]
    rw [if_neg hk]
    by_cases h : baseTest e k.1
    · rw [if_pos h,if_neg fun he => hk ⟨h,he⟩]
    rw [if_neg h]
  exact (counted _ _ he).trans (sum_at e)

end
end Leech24.SwitchTest
