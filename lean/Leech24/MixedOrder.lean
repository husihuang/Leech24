import Leech24.MixedExtension

/-!
# Computing both indices in the mixed moment example
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

def representative (ℓ : Ax) (c : C) := half c.val + iv (bits c.val ℓ • unitZ ℓ)

theorem representative_mem (h : Golay C) (ℓ : Ax) (c : C) :
    representative ℓ c ∈ gamma h ℓ := by
  rw [representative,gamma_iff]
  exact ⟨c.property,by rw [map_zsmul,tot_unitZ,smul_eq_mul,mul_one,sub_self];exact dvd_zero _⟩

theorem gamma_index (h : Golay C) (ℓ : Ax) :
    grid.toAddSubgroup.relIndex (gamma h ℓ).toAddSubgroup = 4096 := by
  refine (relIndex_of_reps _ _ _ (representative_mem h ℓ) ?_ ?_).trans h.size
  · rintro y ⟨c,hc,z,hz,rfl⟩
    refine ⟨⟨c,hc⟩,?_⟩
    change (half c + iv z) - (half c + iv (bits c ℓ • unitZ ℓ)) ∈ grid
    rw [add_sub_add_left_eq_sub,← map_sub,iv_grid,map_sub,map_zsmul,tot_unitZ,smul_eq_mul,mul_one]
    exact hz
  intro a b hab
  obtain ⟨_,he,_⟩ := grid_iff.mp hab
  exact Subtype.ext (half_rep_unique he)

namespace Data

variable (h : Data C O ℓ i)

theorem nontrivial : g O i ∉ h.Γ := fun hg => h.quarter (doubled hg)

theorem two_cosets : h.Γ.toAddSubgroup.relIndex h.N.toAddSubgroup = 2 := by
  let f : Bool → Space := fun b => if b then g O i else 0
  have hm : ∀ b, f b ∈ h.N := by
    intro b
    cases b
    · exact h.N.zero_mem
    exact h.g_mem
  rw [relIndex_of_reps _ _ f hm,Nat.card_eq_fintype_card,Fintype.card_bool]
  · rintro x (hx|⟨y,hy,rfl⟩)
    · exact ⟨false,by simpa [f] using hx⟩
    exact ⟨true,by simpa [f] using hy⟩
  intro a b
  cases a <;> cases b <;> simp [f,h.nontrivial]

theorem order : grid.toAddSubgroup.relIndex h.N.toAddSubgroup = 8192 := by
  rw [← AddSubgroup.relIndex_mul_relIndex grid.toAddSubgroup h.Γ.toAddSubgroup h.N.toAddSubgroup
    (gamma_grid h.toGolay ℓ).sub h.gamma_le,h.two_cosets,gamma_index]

end Data

end
end Leech24.Mixed
