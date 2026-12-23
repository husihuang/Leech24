import Leech24.CompareMass

/-!
# At most eight short representatives outside and twelve inside
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}
variable [Fintype G]

omit [Binary G] in
theorem Four.exception (h : Four V) (f : G → ℕ) {c d : ℕ} (ha : a ∈ V)
    (hf : f a ≤ c) (hg : ∀ b ∈ V, a ≠ b → f b ≤ d) : (∑ x ∈ points V, f x) ≤ c+3*d := by
  have he : a ∈ points V := mem_points.mpr ha
  rw [← Finset.add_sum_erase _ _ he]
  apply Nat.add_le_add hf
  apply le_trans (b := ∑ _ ∈ (points V).erase a, d)
  · apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hb',hb⟩ := Finset.mem_erase.mp hb
    exact hg b (mem_points.mp hb) hb'.symm
  rw [Finset.sum_const,Finset.card_erase_of_mem he,h,smul_eq_mul]

variable {A : Type*} [AddCommGroup A]
namespace Model.Rich
variable {m : Model A G}

theorem light (h : m.Rich U V) (ht : ¬ inside U V t) :
    (∑ x ∈ points V, m.mass U (t+x)) ≤ 8 := by
  by_cases he : ∃ a ∈ V, 3 ≤ m.mass U (t+a)
  · obtain ⟨a,ha,hm⟩ := he
    exact (h.right.exception (fun x => m.mass U (t+x)) ha (m.mass_le h.left _)
      (fun _ hb hne => h.outside ht ha hb hne hm)).trans (by decide)
  push Not at he
  apply le_trans (b := ∑ _ ∈ points V, 2)
  · exact Finset.sum_le_sum fun x hx => Nat.le_of_lt_succ (he x (mem_points.mp hx))
  rw [Finset.sum_const,h.right,smul_eq_mul]

theorem special (h : m.Rich U V) (ht : inside U V t) :
    (∑ x ∈ points V, m.mass U (t+x)) ≤ 12 := by
  obtain ⟨a,ha,hm⟩ := ht
  have hu : m.mass U (t+a) ≤ 0 := by
    rw [mass,Nat.le_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro u he
    obtain ⟨hu,hg⟩ := m.hit.mp he
    exact h.empty ((shift_mem hm).mp hu) hg
  exact h.right.exception (fun x => m.mass U (t+x)) ha hu (fun _ _ _ => m.mass_le h.left _)

end Model.Rich

end
end Leech24.Short
