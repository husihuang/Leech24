import Leech24.TripleMinimum

/-!
# The strict threshold in the three-label argument is necessary
-/
namespace Leech24.TripleTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Real
variable {x y : Space} {j : Ax} {z : ZVec}

def slot (i : Fin 3) : Ax := ⟨i.val,by omega⟩
def v (i : Fin 3) := place (unitZ (slot i)) + place (unitZ (slot i))

theorem v_mem (i : Fin 3) : v i ∈ lattice := twice_unit _

theorem axes (i j : Fin 3) : ⟪v i,v j⟫ = if i = j then 16/3 else 0 := by
  have hh (s t : Ax) : ⟪basisVec s,basisVec t⟫ = if s = t then 1 else 0 := by
    simp [coords_inner,basis_at,mul_ite,eq_comm]
  unfold v
  rw [← two_smul ℝ,← two_smul ℝ,placed_basis,placed_basis]
  simp only [real_inner_smul_left,real_inner_smul_right,hh]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl]
    have ht : d (slot i)^2 = 4/3 := by rw [d_sq,if_pos (show (slot i).val < 3 from i.isLt)]
    nlinarith
  have h' : slot i ≠ slot j := fun ht => h (Fin.ext (show (slot i).val = (slot j).val from congrArg Fin.val ht))
  simp [h,h']

theorem lengths (i : Fin 3) : q (v i) = 16/3 := by
  rw [q,← real_inner_self_eq_norm_sq,axes,if_pos rfl]

theorem diff_bound (hp : 0 < q (x-y)) (hl : q (x-y) < 16) : ¬SameClass lattice x y := by
  rintro ⟨w,hw,he⟩
  have hn : w ≠ 0 := by rintro rfl; simp [he] at hp
  rw [he,q_double] at hl
  linarith [minimum _ hw hn]

theorem nonzero (i : Fin 3) : ¬SameClass lattice (v i) 0 := by
  apply diff_bound <;> rw [sub_zero,lengths] <;> norm_num

theorem separate {i j : Fin 3} (h : i ≠ j) : ¬SameClass lattice (v i) (v j) := by
  apply diff_bound <;> rw [q_sub,lengths,lengths,axes,if_neg h] <;> norm_num

theorem sum_eq : v 0 + v 1 + v 2 = glue + glue := by
  unfold v glue seed
  rw [map_add,map_add]
  change place (unitZ 0) + place (unitZ 0) + (place (unitZ 1)+place (unitZ 1)) +
    (place (unitZ 2)+place (unitZ 2)) = _
  abel

theorem sum_class : SameClass lattice (v 0 + v 1 + v 2) 0 :=
  ⟨glue,glue_mem,by rw [sub_zero,sum_eq]⟩

theorem norm_combination (a b c : ℝ) :
    q (a • v 0 + b • v 1 + c • v 2) = 16/3 * (a^2+b^2+c^2) := by
  rw [q_add,q_add,q_smul,q_smul,q_smul,inner_add_left]
  norm_num [lengths,real_inner_smul_left,real_inner_smul_right,axes,show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 2 by decide]
  ring

theorem minimum_at_glue : q glue = 4 := by
  have ht := norm_combination 1 1 1
  rw [one_smul,one_smul,one_smul,sum_eq,q_double] at ht
  linarith

theorem signs {a b c : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) :
    q (a • v 0 + b • v 1 + c • v 2) = 16 ∧ a • v 0 + b • v 1 + c • v 2 ≠ 0 := by
  have ht : q (a • v 0 + b • v 1 + c • v 2) = 16 := by
    rw [norm_combination]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> norm_num
  exact ⟨ht,fun he => by rw [he,q_zero] at ht;norm_num at ht⟩

end
end Leech24.TripleTest
