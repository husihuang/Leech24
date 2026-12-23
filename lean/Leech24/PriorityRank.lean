import Leech24.FeasibleStep
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The positive support of a lexicographic maximum is affinely independent
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Set Metric Filter
open scoped Topology
variable {L : Submodule ℤ Space} {x c z v : Space} {t : ℝ}

variable {ι : Type*} [Fintype ι] {f : ι → Space} {u : ι → ℝ}

abbrev used (u : ι → ℝ) := {i // 0 < u i}

theorem Priority.kill (h : Priority f x u) {d : ι → ℝ}
    (h₁ : ∑ i, d i = 0) (h₂ : ∑ i, d i • f i = 0)
    (hd : ∀ i, u i = 0 → d i = 0) : ∀ i, d i = 0 := by
  by_contra! hex
  let s := Finset.univ.filter fun i => d i ≠ 0
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using hex
  obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun j => key (f j)) hs
  have hz j (hlt : key (f j) < key (f i)) : d j = 0 :=
    by_contra fun hn => (not_le.mpr hlt) (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  have hu := h.step h₁ h₂ (fun j hj => (hd j hj).ge) i hz
  have hl := h.step (d := fun k => -d k) (by simp [h₁]) (by simp [neg_smul,h₂])
    (fun j hj => by simp [hd j hj]) i (fun j hj => by simp [hz j hj])
  exact (Finset.mem_filter.mp hi).2 (by linarith)

theorem Priority.independent (h : Priority f x u) :
    AffineIndependent ℝ (fun i : used u => f i.val) := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha he
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ha (0:Space),
    Finset.weightedVSubOfPoint_apply] at he
  simp only [vsub_eq_sub,sub_zero] at he
  let d := fun i => if hi : 0 < u i then a ⟨i,hi⟩ else 0
  have use (i : used u) : d i.val = a i := by simp only [d,dif_pos i.property]
  have skip (i : {i // ¬0 < u i}) : d i.val = 0 := by simp only [d,dif_neg i.property]
  have h₁ : ∑ i, d i = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < u i)]
    simp only [use,skip,Finset.sum_const_zero,add_zero]
    exact ha
  have h₂ : ∑ i, d i • f i = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < u i)]
    simp only [use,skip,zero_smul,
      Finset.sum_const_zero,add_zero]
    exact he
  have hd i (hi : u i = 0) : d i = 0 := by simp [d,hi]
  intro i
  have hh := h.kill h₁ h₂ hd i.val
  simp only [d,dif_pos i.property] at hh
  exact hh

theorem Priority.remove (h : Priority f x u) {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : ι → E) :
    ∑ i : used u, u i.val • g i.val = ∑ i, u i • g i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < u i) (fun i => u i • g i)]
  have hz (i : {i // ¬0 < u i}) : u i.val = 0 := le_antisymm (le_of_not_gt i.property) (h.valid.1.1 _)
  simp only [hz,zero_smul,Finset.sum_const_zero,add_zero]

end
end Leech24.Tiling
