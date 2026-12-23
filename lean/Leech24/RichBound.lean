import Leech24.MassTotal

/-!
# The sum-free bound and the estimate in the rich case
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}
variable [Fintype G]

omit [Binary G] in
theorem half (P : G → Prop) (h : ¬ ∃ a b, P a ∧ P b ∧ P (a+b)) :
    2*size P ≤ Fintype.card G := by
  by_cases hp : ∃ a, P a
  · obtain ⟨a,ha⟩ := hp
    let f := fun t => if P t then 1 else 0
    have ht (t : G) : f t+f (t+a) ≤ 1 := by
      unfold f
      by_cases hs : P t
      · have hn : ¬ P (t+a) := fun ht => h ⟨t,a,hs,ha,ht⟩
        simp [hs,hn]
      simp [hs]
      split <;> decide
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
    rw [Finset.sum_add_distrib,sum_shift,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      mul_one,← two_mul] at hh
    rw [size_eq]
    exact hh
  push Not at hp
  simp [size_eq,hp]

variable {A : Type*} [AddCommGroup A]

theorem Model.Rich.bound {m : Model A G} (h : m.Rich U V) :
    2*size m.S ≤ Fintype.card G + 8 := by
  have he (t : G) : (∑ x ∈ points V, m.mass U (t+x)) ≤
      8+4*(if inside U V t then 1 else 0) := by
    split
    · exact h.special ‹_›
    · exact h.light ‹_›
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [m.sum_two h.left h.right,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Finset.mul_sum,← size_eq] at hh
  have ht := inside_le h.left h.right
  omega

end
end Leech24.Short
