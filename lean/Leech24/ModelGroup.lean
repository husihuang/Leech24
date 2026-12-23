import Leech24.LeechEven

/-!
# Closure under addition, parity carries and the scaled integer submodule
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {C : Submodule (ZMod 2) Word} {x y : Space}

theorem inner_zero (C : Submodule (ZMod 2) Word) : Inner C 0 :=
  ⟨0,C.zero_mem,0,by simp,by simp⟩

theorem Inner.add (hx : Inner C x) (hy : Inner C y) (hC : Golay C) : Inner C (x+y) := by
  obtain ⟨c,hc,v,hv,rfl⟩ := hx
  obtain ⟨d,hd,w,hw,rfl⟩ := hy
  refine ⟨c+d,C.add_mem hc hd,v+w+carry c d,?_,?_⟩
  · rw [map_add,map_add]
    exact dvd_add (dvd_add hv hw) (hC.orth hc hd)
  · rw [add_add_add_comm,half_add,map_add,map_add]; abel

theorem Inner.neg (hx : Inner C x) (hC : Golay C) : Inner C (-x) := by
  obtain ⟨c,hc,v,hv,rfl⟩ := hx
  refine ⟨c,hc,-v-bits c,?_,?_⟩
  · rw [map_sub,map_neg]
    have := hC.doubly _ hc
    unfold wt at this
    omega
  · rw [map_sub,map_neg,← half_double]; abel

def shift := quarter 0 + iv (unitZ 0)

theorem outer_iff : Outer C x ↔ ∃ y, Inner C y ∧ x = shift + y := by
  constructor
  · rintro ⟨c,hc,z,hz,rfl⟩
    rw [Int.odd_iff] at hz
    refine ⟨half c+iv (z-unitZ 0),⟨c,hc,z-unitZ 0,?_,rfl⟩,?_⟩
    · rw [map_sub,tot_unitZ]; omega
    · rw [shift,map_sub]; abel
  · rintro ⟨_,⟨c,hc,z,hz,rfl⟩,rfl⟩
    refine ⟨c,hc,z+unitZ 0,?_,?_⟩
    · rw [Int.odd_iff,map_add,tot_unitZ]; omega
    · rw [shift,map_add]; abel

theorem double_shift (hC : Golay C) : Inner C (shift+shift) := by
  refine ⟨1,hC.one,unitZ 0+unitZ 0,by rw [map_add,tot_unitZ]; decide,?_⟩
  rw [shift,add_add_add_comm,quarter_double,map_add,bits_zero,map_zero,sub_zero]

theorem Golay.model_add (hC : Golay C) (hx : x ∈ Model C) (hy : y ∈ Model C) :
    x+y ∈ Model C := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact Or.inl (hx.add hy hC)
  · obtain ⟨v,hv,rfl⟩ := outer_iff.mp hy
    exact Or.inr (outer_iff.mpr ⟨_,hx.add hv hC,by abel⟩)
  · obtain ⟨u,hu,rfl⟩ := outer_iff.mp hx
    exact Or.inr (outer_iff.mpr ⟨_,hu.add hy hC,by abel⟩)
  · obtain ⟨v,hv,rfl⟩ := outer_iff.mp hy
    obtain ⟨u,hu,rfl⟩ := outer_iff.mp hx
    rw [add_add_add_comm]
    exact Or.inl ((double_shift hC).add (hu.add hv hC) hC)

theorem Golay.model_neg (hC : Golay C) (hx : x ∈ Model C) : -x ∈ Model C := by
  rcases hx with hx|hx
  · exact Or.inl (hx.neg hC)
  · obtain ⟨v,hv,rfl⟩ := outer_iff.mp hx
    exact Or.inr (outer_iff.mpr ⟨_,((double_shift hC).add hv hC).neg hC,by abel⟩)

def Golay.halfLattice (hC : Golay C) : Submodule ℤ Space :=
  AddSubgroup.toIntSubmodule {
    carrier := Model C
    zero_mem' := Or.inl (inner_zero C)
    add_mem' := fun hx hy => hC.model_add hx hy
    neg_mem' := fun hx => hC.model_neg hx }

def Golay.lattice (hC : Golay C) : Submodule ℤ Space :=
  hC.halfLattice.map ((√2:ℝ) • (LinearMap.id : Space →ₗ[ℤ] Space))

theorem Golay.lattice_eq (hC : Golay C) : (hC.lattice : Set Space) = Leech C := by
  ext x
  change (∃ y, y ∈ Model C ∧ √2 • y = x) ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (model_iff C y).mp hy
  · intro hx
    have he : √2 • ((√2)⁻¹ • x) = x := by
      rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
    exact ⟨_,(model_iff C _).mpr (he.symm ▸ hx),he⟩

end
end Leech24.Frame
