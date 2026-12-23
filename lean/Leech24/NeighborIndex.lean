import Leech24.CyclicNeighbor

/-!
# The common index, full spans and evenness of the neighbor
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} {n : ℕ} {c x y z : Space} {k j : ℤ}
variable {C : BCode} {h : Golay C} {u : Space}

theorem Primitive.common_num (e : Primitive L c n) (hx : x ∈ L)
    (hk : ⟪(n:ℝ) • c,x⟫ = k) : x ∈ common L c ↔ (n:ℤ) ∣ k := by
  rw [common_mem,and_iff_right hx]
  rw [real_inner_smul_left] at hk
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    apply (Int.cast_injective (α := ℝ))
    rw [Int.cast_mul,Int.cast_natCast,← hk,hm]
  rintro ⟨m,hm⟩
  refine ⟨m,?_⟩
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast e.pos.ne')
  rw [hk,hm,Int.cast_mul,Int.cast_natCast]

theorem Primitive.common_index (e : Primitive h.lattice c n) :
    (common h.lattice c).toAddSubgroup.relIndex h.lattice.toAddSubgroup = n := by
  obtain ⟨u,hu,j,hj⟩ := e.character
  apply cyclic_index _ _ u e.pos hu
  · intro x hx
    obtain ⟨k,hk⟩ := (even_lattice h).self_dual_subset e.period x hx
    refine ⟨k,(e.common_num (h.lattice.sub_mem hx (h.lattice.smul_mem k hu))
      (k := (n:ℤ)*(-k*j)) ?_).mpr (dvd_mul_right _ _)⟩
    rw [inner_sub_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hk,hj]
    push_cast; ring
  intro k
  have he : ⟪(n:ℝ) • c,k • u⟫ = ((k+(n:ℤ)*(k*j):ℤ):ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hj]
    push_cast; ring
  rw [e.common_num (h.lattice.smul_mem k hu) he,dvd_add_left (dvd_mul_right _ _)]

theorem Primitive.in_common (e : Primitive h.lattice c n) (hx : x ∈ h.lattice) :
    (n:ℝ) • x ∈ common h.lattice c := by
  apply common_mem.mpr
  constructor
  · rw [← Int.cast_natCast,Int.cast_smul_eq_zsmul]
    exact h.lattice.smul_mem _ hx
  have ht := (even_lattice h).self_dual_subset e.period x hx
  rwa [real_inner_smul_right,← real_inner_smul_left]

theorem Primitive.common_span (e : Primitive h.lattice c n) :
    Submodule.span ℝ (common h.lattice c : Set Space) = ⊤ := by
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := h.lattice)]
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ Submodule.span ℝ (common h.lattice c : Set Space)
  rw [← Submodule.smul_mem_iff _ (show (n:ℝ) ≠ 0 by exact_mod_cast e.pos.ne')]
  exact Submodule.subset_span (e.in_common hx)

theorem Primitive.neighbor_even (e : Primitive h.lattice c n) :
    EvenSq (neighbor h.lattice c : Set Space) := by
  intro x hx
  obtain ⟨k,hk⟩ := neighbor_mem.mp hx
  obtain ⟨hz,j,hj⟩ := common_mem.mp hk
  obtain ⟨w,hw⟩ := even_lattice h _ hz
  refine ⟨k^2+k*j+w,?_⟩
  have he : x = (k:ℝ) • c + (x-k • c) := by rw [Int.cast_smul_eq_zsmul]; abel
  conv => lhs; rw [he]
  rw [q_add,q_smul,e.norm,real_inner_smul_left,hj,hw]
  push_cast; ring

theorem even_minimum (he : EvenSq (L : Set Space)) : MinSq (L : Set Space) 2 := by
  intro x hx hn
  obtain ⟨k,hk⟩ := he x hx
  have h₁ : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith [q_pos hn])
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith

end
end Leech24.Cover
