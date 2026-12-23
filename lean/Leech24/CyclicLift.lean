import Leech24.NeighborVolume

/-!
# A shortest lift of the cyclic character and its values on the neighbor
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} {n : ℕ} {c x y z : Space} {k j : ℤ}
variable {C : BCode} {h : Golay C} {u : Space}

structure Lift (L : Submodule ℤ Space) (c : Space) (n : ℕ) (x : Space) : Prop where
  on_base : ∀ y ∈ common L c, ∃ j : ℤ, ⟪x,y⟫ = n*j
  at_c : ∃ j : ℤ, ⟪x,c⟫ = 1 + n*j
  bound : ∀ y ∈ neighbor L c, q y = 2 → -(n:ℝ) ≤ ⟪x,y⟫ ∧ ⟪x,y⟫ ≤ n

theorem Primitive.lift (e : Primitive h.lattice c n) : ∃ x, Lift h.lattice c n x := by
  obtain ⟨v,hv,j,hj⟩ := e.character
  letI := e.discrete
  obtain ⟨w,hw,he⟩ := Voronoi.nearest (neighbor h.lattice c) v
  have h₀ := e.neighbor_even.self_dual_subset hw
  refine ⟨(n:ℝ) • (v-w),?_,?_,?_⟩
  · intro z hz
    obtain ⟨k,hk⟩ := ((even_lattice h).self_dual_subset hv z (common_le _ _ hz)).sub
      (h₀ z (common_neighbor _ _ hz))
    exact ⟨k,by rw [real_inner_smul_left,inner_sub_left,hk]⟩
  · obtain ⟨k,hk⟩ := h₀ c (generator _ _)
    rw [real_inner_smul_left,real_inner_comm] at hj
    refine ⟨j-k,?_⟩
    rw [real_inner_smul_left,inner_sub_left,hk,Int.cast_sub]
    linarith
  intro y hy hy'
  have hu := he y hy
  have hl := he _ ((neighbor h.lattice c).neg_mem hy)
  rw [inner_neg_right,q_neg] at hl
  rw [real_inner_smul_left]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  constructor <;> nlinarith

theorem Lift.value (a : Lift L c n x) (hy : y - k • c ∈ common L c) :
    ∃ j : ℤ, ⟪x,y⟫ = k + (n:ℝ)*j := by
  obtain ⟨r,hr⟩ := a.on_base _ hy
  obtain ⟨s,hs⟩ := a.at_c
  rw [inner_sub_right,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hs] at hr
  exact ⟨r+k*s,by push_cast; linarith⟩

theorem Lift.divisible (a : Lift L c n x) (e : Primitive L c n)
    (hy : y ∈ neighbor L c) (he : ⟪x,y⟫ = n*j) : y ∈ L := by
  obtain ⟨k,hk⟩ := neighbor_mem.mp hy
  obtain ⟨r,hr⟩ := a.value hk
  have hd : (n:ℤ) ∣ k := by
    refine ⟨j-r,?_⟩
    apply (Int.cast_injective (α := ℝ))
    push_cast; linarith
  simpa using L.add_mem (common_le _ _ hk) ((e.mem_iff _).mpr hd)

theorem Lift.one (a : Lift L c n x) (e : Primitive L c n)
    (hy : y ∈ neighbor L c) (he : ⟪x,y⟫ = 1 + n*j) : y-c ∈ L := by
  obtain ⟨r,hr⟩ := a.at_c
  exact a.divisible e ((neighbor L c).sub_mem hy (generator _ _)) (j := j-r)
    (by rw [inner_sub_right,he,hr]; push_cast; ring)

end
end Leech24.Cover
