import Leech24.PriceSound

/-!
# From actual lifts of a subcode to all capacity inequalities
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {p : ℤ} {g : Space}
  {r : ZVec} {D : Parts} {σ : Finset Ax} {C : BCode} {t : ℕ}

def toKind (D : Parts) (σ : Finset Ax) (hC : C ≤ code N) (c : C) : Kind :=
  (D.weights c.val,bitH σ (Submodule.inclusion hC c))

theorem toKind_zero (hN : ExactGrid N) (D : Parts) (σ : Finset Ax) (hC : C ≤ code N) :
    toKind D σ hC 0 = origin := by
  rw [toKind,map_zero,bitH_zero hN,Submodule.coe_zero,D.weights_zero]; rfl

theorem OddData.cap (h : OddData N F p g r)
    (he : Oriented p r (D.labels p) σ) (hC : C ≤ code N)
    (t : ℕ) (k : ℤ) (s : ℕ) (hw : admissibleRow p k s) (U : Finset C) :
    ∑ c ∈ U, amount ⟨p,D.sizes,t⟩ (toKind D σ hC c) k s ≤ (layerLimit p s:ℤ) := by
  rw [admissibleRow,decide_eq_true_eq] at hw
  let a (c : code N) := (allowed p k r c s).card
  let f := Submodule.inclusion hC
  have hh : ∑ c ∈ U, a (f c) ≤ layerLimit p s := by
    rw [← Finset.sum_image (f := a) (Submodule.inclusion_injective hC).injOn]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
      (h.capacity hw.1 hw.2.1 hw.2.2)
  have hh' : (∑ c ∈ U, (a (f c):ℤ)) ≤ (layerLimit p s:ℤ) := by exact_mod_cast hh
  refine le_trans (Finset.sum_le_sum ?_) hh'
  intro c _
  simp only [amount,toKind,D.grouped_eq]
  exact profile_count h.small he h.grid hw.2.2 k (f c)

theorem OddData.single (h : OddData N F p g r)
    (he : Oriented p r (D.labels p) σ) (t : ℕ)
    (k : ℤ) (s : ℕ) (hw : admissibleRow p k s) :
    amount ⟨p,D.sizes,t⟩ origin k s ≤ (layerLimit p s:ℤ) := by
  have hh := h.cap he le_rfl t k s hw {0}
  rwa [Finset.sum_singleton,toKind_zero h.grid] at hh

theorem OddData.pair (h : OddData N F p g r)
    (he : Oriented p r (D.labels p) σ) (hC : C ≤ code N) (t : ℕ)
    (k : ℤ) (s : ℕ) (hw : admissibleRow p k s) (c : C) (hc : c ≠ 0) :
    amount ⟨p,D.sizes,t⟩ origin k s +
    amount ⟨p,D.sizes,t⟩ (toKind D σ hC c) k s ≤ (layerLimit p s:ℤ) := by
  have hh := h.cap he hC t k s hw {0,c}
  rwa [Finset.sum_pair (Ne.symm hc),toKind_zero h.grid] at hh

end
end Leech24.Frame
