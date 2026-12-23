import Leech24.TwistedHalf

/-!
# The added quarter-integral generator and the two cosets
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

def g (O : Finset Ax) (i : Ax) : Space :=
  (1/2:ℝ) • (half (word Oᶜ) + iv (unitZ i))

theorem double_g (O : Finset Ax) (i : Ax) :
    g O i + g O i = half (word Oᶜ) + iv (unitZ i) := by
  rw [g,← add_smul]
  norm_num

theorem bit_on (S : Finset Ax) (j : Ax) : bits (word S) j = if j ∈ S then 1 else 0 := by
  rw [← mask_supp,supp_word,mask_at]

theorem doubled {h : Golay C} (hx : x ∈ gamma h ℓ) : x+x ∈ grid := by
  obtain ⟨c,hc,z,_,rfl⟩ := hx
  rw [add_add_add_comm,half_double,← map_add,← map_add,iv_grid,map_add,map_add]
  have he := h.doubly c hc
  unfold wt at he
  omega

namespace Data

variable (h : Data C O ℓ i)

abbrev Γ := gamma h.toGolay ℓ

theorem two_g : g O i + g O i ∈ h.Γ := by
  rw [double_g,gamma_iff]
  exact ⟨h.comp,by rw [tot_unitZ,bit_on,if_pos h.inside,sub_self]; exact dvd_zero _⟩

include h in
theorem quarter : g O i + g O i ∉ grid := by
  intro he
  rw [double_g] at he
  obtain ⟨z,hz,_⟩ := grid_iff.mp he
  have hh : word Oᶜ = 0 :=
    half_rep_unique (v := 0) (w := z) (z := unitZ i) (by rw [hz,half_zero,zero_add,sub_self,map_zero])
  have ht := bit_on Oᶜ ℓ
  rw [if_pos h.inside,hh,bits_zero,Pi.zero_apply] at ht
  contradiction

def N : Submodule ℤ Space :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | x ∈ h.Γ ∨ ∃ y ∈ h.Γ, x = g O i + y}
    zero_mem' := Or.inl h.Γ.zero_mem
    add_mem' := by
      rintro x y (hx|⟨u,hu,rfl⟩) (hy|⟨v,hv,rfl⟩)
      · exact Or.inl (h.Γ.add_mem hx hy)
      · exact Or.inr ⟨_,h.Γ.add_mem hx hv,by abel⟩
      · exact Or.inr ⟨_,h.Γ.add_mem hu hy,by abel⟩
      · exact Or.inl (by rw [add_add_add_comm];exact h.Γ.add_mem h.two_g (h.Γ.add_mem hu hv))
    neg_mem' := by
      rintro x (hx|⟨u,hu,rfl⟩)
      · exact Or.inl (h.Γ.neg_mem hx)
      exact Or.inr ⟨_,h.Γ.neg_mem (h.Γ.add_mem h.two_g hu),by abel⟩ }

theorem gamma_le : h.Γ ≤ h.N := fun _ hx => Or.inl hx

theorem g_mem : g O i ∈ h.N := Or.inr ⟨0,h.Γ.zero_mem,(add_zero _).symm⟩

theorem generated : h.N = h.Γ ⊔ Submodule.span ℤ {g O i} := by
  refine le_antisymm ?_ (sup_le h.gamma_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h.g_mem)))
  rintro x (hx|⟨u,hu,rfl⟩)
  · exact Submodule.mem_sup_left hx
  exact Submodule.mem_sup.mpr ⟨u,hu,g O i,Submodule.subset_span rfl,add_comm _ _⟩

theorem double_out (hy : y ∈ h.Γ) : (g O i+y)+(g O i+y) ∉ grid := by
  rw [add_add_add_comm]
  intro he
  exact h.quarter (by simpa only [add_sub_cancel_right] using grid.sub_mem he (doubled hy))

theorem exact_grid : ExactGrid h.N := by
  intro z
  refine ⟨?_,fun hz => h.gamma_le ((gamma_grid _ _ z).mpr hz)⟩
  rintro (hz|⟨y,hy,he⟩)
  · exact (gamma_grid _ _ z).mp hz
  exact (h.double_out hy (by rw [← he]; exact double_grid z)).elim

end Data

end
end Leech24.Mixed
