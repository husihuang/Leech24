import Leech24.OutsideOctad
import Leech24.ModelVolume
import Leech24.GolayPolynomial

/-!
# The half-integral subgroup of the mixed moment example
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

structure Data (C : BCode) (O : Finset Ax) (ℓ i : Ax) : Prop extends Marked C O where
  inside : ℓ ∈ Oᶜ
  outside : i ∈ O

def InnerSite (C : BCode) (ℓ : Ax) (x : Space) :=
  ∃ c ∈ C, ∃ z, 2 ∣ tot z - bits c ℓ ∧ x = half c + iv z

theorem zero_site (C : BCode) (ℓ : Ax) : InnerSite C ℓ 0 :=
  ⟨0,C.zero_mem,0,by simp,by simp⟩

theorem inner_add (h : Golay C) (hx : InnerSite C ℓ x) (hy : InnerSite C ℓ y) :
    InnerSite C ℓ (x+y) := by
  obtain ⟨c,hc,z,hz,rfl⟩ := hx
  obtain ⟨d,hd,v,hv,rfl⟩ := hy
  refine ⟨c+d,C.add_mem hc hd,z+v+carry c d,?_,?_⟩
  · have ht := congrFun (bits_add c d) ℓ
    simp only [Pi.add_apply] at ht
    have he : 2 ∣ tot (carry c d) := h.orth hc hd
    rw [map_add,map_add]
    omega
  rw [add_add_add_comm,half_add,map_add,map_add]
  abel

theorem inner_neg (h : Golay C) (hx : InnerSite C ℓ x) : InnerSite C ℓ (-x) := by
  obtain ⟨c,hc,z,hz,rfl⟩ := hx
  refine ⟨c,hc,-z-bits c,?_,?_⟩
  · have ht := h.doubly c hc
    rw [map_sub,map_neg]
    unfold wt at ht
    omega
  rw [map_sub,map_neg,← half_double]
  abel

def gamma (h : Golay C) (ℓ : Ax) : Submodule ℤ Space :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | InnerSite C ℓ x}
    zero_mem' := zero_site C ℓ
    add_mem' := inner_add h
    neg_mem' := inner_neg h }

theorem gamma_iff (h : Golay C) :
    half c + iv z ∈ gamma h ℓ ↔ c ∈ C ∧ 2 ∣ tot z - bits c ℓ := by
  constructor
  · rintro ⟨d,hd,v,hv,he⟩
    have hc : c = d := half_rep_unique (v := 0) (by rw [he,sub_self,map_zero])
    subst d
    have ht := iv_injective (add_left_cancel he)
    exact ⟨hd,ht.symm ▸ hv⟩
  exact fun ⟨hc,hz⟩ => ⟨c,hc,z,hz,rfl⟩

theorem gamma_grid (h : Golay C) (ℓ : Ax) : ExactGrid (gamma h ℓ) := by
  intro z
  simpa using (gamma_iff (ℓ := ℓ) (c := 0) (z := z) h)

theorem gamma_min (h : Golay C) (ℓ : Ax) : MinSq (gamma h ℓ : Set Space) 2 := by
  rintro x ⟨c,hc,z,hz,rfl⟩ hn
  by_cases he : c = 0
  · subst c
    simp only [half_zero,zero_add] at hn ⊢
    exact grid_min _ ((iv_grid _).mpr (by simpa using hz)) hn
  have hw : (8:ℝ) ≤ wt c := by exact_mod_cast h.dist _ hc he
  linarith only [hw,norm_rep_lower c z]

instance gamma_discrete (h : Golay C) (ℓ : Ax) : DiscreteTopology (gamma h ℓ) :=
  discrete_of_min _ (by norm_num : (0:ℝ) < 2) (gamma_min h ℓ)

instance gamma_full (h : Golay C) (ℓ : Ax) : IsZLattice ℝ (gamma h ℓ) :=
  ⟨top_unique (by
    rw [← IsZLattice.span_top (K := ℝ) (L := grid)]
    exact Submodule.span_mono (gamma_grid h ℓ).sub)⟩

end
end Leech24.Mixed
