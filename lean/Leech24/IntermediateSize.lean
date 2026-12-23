import Leech24.CodePreimage

/-!
# Covolume and dual minimum at the selected index
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}
variable [DiscreteTopology L] [IsZLattice ℝ L]
variable (c : Projection (twice L) L Word) (B : BCode)

instance precode_discrete : DiscreteTopology (precode c B) :=
  DiscreteTopology.of_subset (s := (L : Set Space)) inferInstance (precode_le c B)

instance precode_full : IsZLattice ℝ (precode c B) := by
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := L)]
  refine Submodule.span_le.mpr fun x hx => ?_
  have hh : x+x ∈ precode c B := twice_precode c B (mem_twice.mpr ⟨x,hx,rfl⟩)
  have ht := (Submodule.span ℝ (precode c B : Set Space)).smul_mem (1/2:ℝ)
    (Submodule.subset_span hh)
  rw [← two_smul ℝ,smul_smul] at ht
  norm_num at ht
  exact ht

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem precode_dual (hu : Dual (precode c B) u) : Dual L (u+u) := by
  intro y hy
  rw [inner_add_left,← inner_add_right]
  exact hu _ (twice_precode c B (mem_twice.mpr ⟨y,hy,rfl⟩))

omit [IsZLattice ℝ L] in
theorem precode_dual_min (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) (hu : Dual (precode c B) u) (hn : u ≠ 0) :
    64/100 < q u := by
  have he : u+u ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero hn
  have ht := dual_minimum (by simp [Space,Ax]) hm hc (precode_dual c B hu) he
  rw [q_double] at ht; linarith

theorem precode_vol {j : ℕ} (hj : j ≤ 24) (hb : Nat.card B = 2^(24-j)) :
    ZLattice.covolume (precode c B) = 2^j * ZLattice.covolume L := by
  have ha := ZLattice.covolume_div_covolume_eq_relIndex' _ _ (precode_le c B)
  rw [precode_index c B hj hb,Nat.cast_pow,Nat.cast_ofNat] at ha
  exact (div_eq_iff (ZLattice.covolume_pos L MeasureTheory.volume).ne').mp ha

end
end Leech24.Intermediate
