import Leech24.RowWitness

/-!
# Counting short labels in a translate of a binary plane
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}
variable [Fintype G]

def block (U : AddSubgroup G) (a : G) : Finset G := Finset.univ.filter (fun t => t+a ∈ U)

omit [Binary G] in
@[simp] theorem mem_block : t ∈ block U a ↔ t+a ∈ U := by simp [block]

theorem block_card (U : AddSubgroup G) (a : G) : (block U a).card = (points U).card := by
  apply Finset.card_bij' (fun t _ => t+a) (fun t _ => t+a)
  · intro t ht; exact mem_points.mpr (mem_block.mp ht)
  · intro t ht; simpa using ht
  · intro t _; simp
  intro t _; simp

theorem block_shift (h : u ∈ U) (a : G) : block U (a+u) = block U a := by
  ext
  rw [mem_block,mem_block,← add_assoc,shift_mem h]

variable {A : Type*} [AddCommGroup A]

namespace Model
variable (m : Model A G)

def hits (U : AddSubgroup G) (a : G) := (block U a).filter m.S
def mass (U : AddSubgroup G) (a : G) := (m.hits U a).card

omit [Binary G] in
@[simp] theorem hit : t ∈ m.hits U a ↔ t+a ∈ U ∧ m.S t := by simp [hits]

theorem mass_shift (h : u ∈ U) (a : G) : m.mass U (a+u) = m.mass U a := by
  rw [mass,mass,hits,hits,block_shift h]

theorem mass_le (h : Four U) (a : G) : m.mass U a ≤ 4 :=
  (Finset.card_filter_le _ _).trans (le_of_eq ((block_card U a).trans h))

theorem Full.mass {m : Model A G} (h : Four U) (ha : m.Full U a) : m.mass U a = 4 := by
  have hh : m.hits U a = block U a := by
    ext
    rw [m.hit,mem_block,and_iff_left_iff_imp]
    exact fun ht => ha ht
  rw [Model.mass,hh,block_card]
  exact h

end Model

end
end Leech24.Short
