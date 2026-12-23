import Leech24.FirstShell
import Leech24.SharpPolynomial
import Leech24.Phase

/-!
# The sharp potential on pairs of minimal vectors
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

open Zonal
variable {h : Golay C}

theorem min_lattice (h : Golay C) : MinSq (h.lattice : Set Space) 4 := by
  rw [h.lattice_eq]; exact h.minimum

theorem even_lattice (h : Golay C) : EvenSq (h.lattice : Set Space) := by
  rw [h.lattice_eq]; exact h.even

theorem dot_bounds (hx : x ∈ sphere h 4) (hy : y ∈ h.lattice) (hne : y ≠ x)
    (ho : y ≠ -x) : -q y/2 ≤ ⟪x,y⟫ ∧ ⟪x,y⟫ ≤ q y/2 := by
  obtain ⟨hx,h4⟩ := mem_sphere.mp hx
  have hl := min_lattice h _ (h.lattice.add_mem hx hy)
    (fun he => ho (eq_neg_of_add_eq_zero_right he))
  have hu := min_lattice h _ (h.lattice.sub_mem hx hy)
    (sub_ne_zero.mpr (Ne.symm hne))
  rw [q_add] at hl
  rw [q_sub] at hu
  constructor <;> linarith

theorem dot_range (hx : x ∈ sphere h 4) (hy : y ∈ sphere h 4) (hne : y ≠ x)
    (ho : y ≠ -x) : ∃ k : ℤ, ⟪x,y⟫ = k ∧ -2 ≤ k ∧ k ≤ 2 := by
  obtain ⟨hy,h4⟩ := mem_sphere.mp hy
  obtain ⟨k,hk⟩ := (even_lattice h).self_dual_subset (mem_sphere.mp hx).1 _ hy
  obtain ⟨hl,hu⟩ := dot_bounds hx hy hne ho
  exact ⟨_,hk,by exact_mod_cast (show (-2:ℝ) ≤ (k:ℝ) by linarith),
    by exact_mod_cast (show (k:ℝ) ≤ 2 by linarith)⟩

theorem first_ne (hx : x ∈ sphere h 4) : x ≠ 0 := by
  have hh := (mem_sphere.mp hx).2
  intro he
  rw [he,q_zero] at hh; norm_num at hh

def unitPt (x : Space) := (1/2:ℝ) • x

theorem unit_q (hx : x ∈ sphere h 4) : q (unitPt x) = 1 := by
  rw [unitPt,q_smul,(mem_sphere.mp hx).2]; norm_num

theorem unit_inner (x y : Space) : ⟪unitPt x,unitPt y⟫ = ⟪x,y⟫/4 := by
  rw [unitPt,unitPt,real_inner_smul_left,real_inner_smul_right]; ring

theorem sharp_value (hx : x ∈ sphere h 4) (hy : y ∈ sphere h 4) :
    sharp ⟪unitPt x,unitPt y⟫ =
      (if y = x then (98280:ℝ) else 0) + if y = -x then 98280 else 0 := by
  have hne : -x ≠ x := by
    intro he
    have hh := congrArg (fun t => ⟪x,t⟫) he
    simp only [inner_neg_right,real_inner_self_eq_norm_sq] at hh
    change -q x = q x at hh
    linarith [(mem_sphere.mp hx).2]
  rw [unit_inner]
  by_cases he : y = x
  · subst y
    rw [if_pos rfl,if_neg hne.symm,real_inner_self_eq_norm_sq,← q,(mem_sphere.mp hx).2]
    norm_num [sharp]
  rw [if_neg he,zero_add]
  by_cases ho : y = -x
  · rw [if_pos ho,ho,inner_neg_right,real_inner_self_eq_norm_sq,← q,(mem_sphere.mp hx).2]
    norm_num [sharp]
  obtain ⟨k,hk,hl,hu⟩ := dot_range hx hy he ho
  rw [if_neg ho,hk,sharp_at k ⟨hl,hu⟩]

theorem sharp_row (hx : x ∈ sphere h 4) :
    (∑ y ∈ sphere h 4, sharp ⟪unitPt x,unitPt y⟫) = 196560 := by
  rw [Finset.sum_congr rfl (fun _ hy => sharp_value hx hy),Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',if_pos hx,if_pos (neg_mem hx)]
  norm_num

end Shell

end
end Leech24.Frame
