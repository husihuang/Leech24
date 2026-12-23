import Leech24.OctadCount

/-!
# Weight distribution (D1) without a moment-system assumption
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space}

theorem zero_shell (N : Submodule ℤ Space) : shell N 0 = {0} := by
  ext c
  rw [mem_shell,Finset.mem_singleton,Finset.card_eq_zero]
  constructor
  · exact fun h => supp_inj (h.2.trans supp_zero.symm)
  · rintro rfl; exact ⟨(code N).zero_mem,supp_zero⟩

def num (N : Submodule ℤ Space) (n : ℕ) := (shell N n).card

theorem weight_count (N : Submodule ℤ Space) (k : ℕ) :
    (∑ c : Word, if c ∈ code N ∧ (supp c).card = k then 1 else 0) = num N k := by
  rw [Finset.sum_boole,Nat.cast_id]
  rfl

theorem GoodCode.partition (h : GoodCode N) :
    num N 0 + num N 8 + num N 12 + num N 16 + num N 24 = 4096 := by
  have he c : (if c ∈ code N then (1:ℕ) else 0) =
      (if c ∈ code N ∧ (supp c).card = 0 then 1 else 0) +
      (if c ∈ code N ∧ (supp c).card = 8 then 1 else 0) +
      (if c ∈ code N ∧ (supp c).card = 12 then 1 else 0) +
      (if c ∈ code N ∧ (supp c).card = 16 then 1 else 0) +
      (if c ∈ code N ∧ (supp c).card = 24 then 1 else 0) := by
    by_cases hc : c ∈ code N
    · rcases h.weights hc with h|h|h|h|h <;> simp [h,hc]
    · simp [hc]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ => he c
  simp only [Finset.sum_add_distrib,weight_count] at hh
  rw [Finset.sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card] at hh
  exact hh.symm.trans h.size

theorem GoodCode.equation_D1 (h : GoodCode N) :
    num N 0 = 1 ∧ num N 8 = 759 ∧ num N 12 = 2576 ∧ num N 16 = 759 ∧ num N 24 = 1 ∧
    ∀ n, n ∉ ({0,8,12,16,24} : Finset ℕ) → num N n = 0 := by
  have h₀ : num N 0 = 1 := by rw [num,zero_shell,Finset.card_singleton]
  have h₈ : num N 8 = 759 := h.octads
  have h₁₆ : num N 16 = 759 := (h.complement_count 16 8 rfl).trans h₈
  have h₂₄ : num N 24 = 1 := (h.complement_count 24 0 rfl).trans h₀
  refine ⟨h₀,h₈,by have := h.partition; omega,h₁₆,h₂₄,?_⟩
  intro n hn
  apply Finset.card_eq_zero.mpr
  refine Finset.eq_empty_of_forall_notMem fun c hc => hn ?_
  obtain ⟨hc,he⟩ := mem_shell.mp hc
  simpa only [← he,Finset.mem_insert,Finset.mem_singleton] using h.weights hc

theorem recover_code {G : Type*} [AddCommGroup G] (p : Projection grid N G)
    (hn : Nat.card G = 8192) (hN : ExactGrid N) (hd : DistanceEight N)
    (h₄ : Doubles N) (h₈ : NoEight N) (h : NoNearest N) : GoodCode N := by
  obtain ⟨x,hx,ho⟩ := h₈.four_exists p hN hd hn
  have ht := doubled_one h₄ hx ho
  obtain ⟨d,z,rfl⟩ := h₄.nearest hx ho
  exact ⟨hd,h.selfOrth hN hx,card_perfect hN hd h₄ h₈ p hn,ht⟩

end
end Leech24.Frame
