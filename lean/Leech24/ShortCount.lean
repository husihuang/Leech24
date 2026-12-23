import Leech24.RichOfHeavy

/-!
# The two combinatorial bounds of Section 4.2
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)
variable [Fintype G]

theorem Base.sparse {m : Model A G} (h : m.Base V)
    (hn : ¬ ∃ a b, m.heavy V a ∧ m.heavy V b ∧ m.heavy V (a+b)) :
    8*size m.S ≤ 5*Fintype.card G + 8 := by
  have ht (t : G) : m.mass V t ≤
      2+(if m.heavy V t then 1 else 0)+(if t ∈ V then 1 else 0) := by
    have hu := h.maximum t
    by_cases hi : t ∈ V
    · rw [if_pos hi]
      omega
    by_cases he : m.heavy V t
    · rw [if_pos he]
      omega
    have hj : m.mass V t < 3 := lt_of_not_ge fun hh => he ⟨hi,hh⟩
    omega
  have hb := half _ hn
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [m.sum_mass h.four,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← size_eq (m.heavy V),← Finset.card_filter] at hh
  have hc : (Finset.univ.filter (· ∈ V)).card = 4 := h.four
  omega

theorem count :
    2*size m.S ≤ Fintype.card G+8 ∨ 8*size m.S ≤ 5*Fintype.card G+8 := by
  by_cases hl : ∃ a b, m.S a ∧ m.S b ∧ m.S (a+b)
  · obtain ⟨a,b,ha,hb,hc⟩ := hl
    have hv := m.base_of_line ha hb hc
    by_cases hh : ∃ x y, m.heavy (plane a b) x ∧ m.heavy (plane a b) y ∧
        m.heavy (plane a b) (x+y)
    · obtain ⟨x,y,hx,hy,hz⟩ := hh
      obtain ⟨U,hu⟩ := m.rich_of_heavy hv hx hy hz
      exact Or.inl hu.bound
    exact Or.inr (hv.sparse hh)
  exact Or.inl ((half _ hl).trans (Nat.le_add_right _ _))

end Model

end
end Leech24.Short
