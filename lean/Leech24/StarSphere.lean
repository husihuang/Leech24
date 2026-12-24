import Leech24.StarSimplex
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# The empty ball has exactly its 25 indicated lattice contacts
-/
namespace Leech24.StarTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Angle
open Real (sqrt)
variable {z : ZVec} {i j : Ax} {x y : Space}

theorem p_span (G : Submodule ℝ Space) (h : ∀ i, p i ∈ G) : ⊤ ≤ G := by
  have hh : (∑ i, p i) = √33 • line := by
    have hsum := basis_sum line
    simp only [line_at,one_smul] at hsum
    simp only [p_eq,sum_add_distrib,hsum,sum_const,card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ,Fintype.card_fin]
    rw [← a_eq,add_smul,one_smul,mul_smul]
    norm_num [Ax]
  have hl : line ∈ G := by
    have ht := G.smul_mem (√33)⁻¹ (G.sum_mem (t := Finset.univ) (f := p) (fun i _ => h i))
    rwa [hh,inv_smul_smul₀ (by positivity : √33 ≠ 0)] at ht
  intro x _
  rw [← basis_sum x]
  apply G.sum_mem
  intro i _
  apply G.smul_mem
  have ht := G.sub_mem (h i) (G.smul_mem a hl)
  rwa [p_eq,add_sub_cancel_right] at ht

instance : IsZLattice ℝ lattice where
  span_top := top_unique (p_span _ fun i => Submodule.subset_span
    (show p i ∈ (lattice : Set Space) from ⟨unitZ i,rfl⟩))

def point : Node → Space := Fin.cases 0 p

@[simp] theorem point_zero : point 0 = 0 := rfl
@[simp] theorem point_succ (i : Ax) : point i.succ = p i := rfl

theorem independent : AffineIndependent ℝ point := by
  rw [affineIndependent_iff_linearIndependent_vsub _ _ 0]
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (p_span _ ?_) ?_
  · intro i
    exact Submodule.subset_span ⟨⟨i.succ,Fin.succ_ne_zero _⟩,by
      simp [vsub_eq_sub]⟩
  change Fintype.card {i : Fin 25 // i ≠ 0} = finrank ℝ (EuclideanSpace ℝ (Fin 24))
  rw [finrank_euclideanSpace]
  decide

theorem point_mem : ∀ i, point i ∈ lattice := by
  intro i
  cases i using Fin.cases with
  | zero => exact lattice.zero_mem
  | succ j => exact ⟨unitZ j,rfl⟩

theorem point_radius : ∀ i, q (point i-c) = 98/99 := by
  intro i
  cases i using Fin.cases with
  | zero => rw [point_zero,zero_sub,q_neg,c_q]
  | succ j => exact eq_radius _

theorem int_sq (t : ℤ) : t ≤ t^2 := by
  have : t ≤ 0 ∨ 1 ≤ t := by omega
  rcases this with h | h <;> nlinarith

theorem int_eq {t : ℤ} (h : t = t^2) : t = 0 ∨ t = 1 := by
  have : t*(t-1) = 0 := by linarith
  rwa [mul_eq_zero,sub_eq_zero] at this

theorem norm_num_ge (z : ZVec) : tot z ≤ normNum z := by
  rw [tot_eq,normNum_eq]
  exact sum_le_sum (fun i _ => int_sq _)

theorem eq_z (h : tot z = normNum z) : ∀ i, z i = 0 ∨ z i = 1 := by
  rw [tot_eq,normNum_eq] at h
  have ht := (sum_eq_sum_iff_of_le (s := univ) (f := z) (g := fun i => z i ^ 2)
    (fun i _ => int_sq _)).mp h
  exact fun i => int_eq (ht i (mem_univ i))

theorem sum_one (h : tot z = normNum z) (hs : tot z = 0 ∨ tot z = 1) :
    z = 0 ∨ ∃ i, z = unitZ i := by
  have hp (i : Ax) : 0 ≤ z i := by have := eq_z h i;omega
  by_cases hz : z = 0
  · exact Or.inl hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have he := (eq_z h i).resolve_left hi
  refine Or.inr ⟨i,?_⟩
  funext j
  by_cases hij : j = i
  · subst j;simp [unitZ,he]
  have hu : z i + z j ≤ tot z := by
    rw [tot_eq,← sum_pair (Ne.symm hij)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hp k)
  have h₀ := hp j
  have : z j = 0 := by omega
  simp [unitZ,hij,this]

theorem empty (hx : x ∈ lattice) :
    98/99 ≤ q (x-c) ∧ (q (x-c) = 98/99 ↔ x ∈ Set.range point) := by
  obtain ⟨z,rfl⟩ := membership.mp hx
  have ht : (tot z:ℝ) ≤ normNum z := by exact_mod_cast norm_num_ge z
  have hs : (tot z:ℝ) ≤ (tot z:ℝ)^2 := by exact_mod_cast int_sq (tot z)
  refine ⟨by rw [distance];linarith only [hs,ht],?_,?_⟩
  · intro he
    rw [distance] at he
    have h₁ : tot z = normNum z := by
      exact_mod_cast (show (tot z:ℝ) = normNum z by linarith only [he,hs,ht])
    have h₂ : tot z = tot z ^ 2 := by
      exact_mod_cast (show (tot z:ℝ) = (tot z:ℝ)^2 by linarith only [he,hs,ht])
    rcases sum_one h₁ (int_eq h₂) with h|⟨i,h⟩
    · exact ⟨0,by rw [h,map_zero,point_zero]⟩
    exact ⟨i.succ,by rw [h];rfl⟩
  rintro ⟨i,he⟩
  rw [← he]
  exact point_radius _

end
end Leech24.StarTest
