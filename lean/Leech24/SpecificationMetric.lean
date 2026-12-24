import Leech24.Specification
import Leech24.Optimality

/-!
# Direct checks of the coordinate model and the two attained radii
-/
namespace Leech24.Specification
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Packing
open Real (sqrt)

theorem code_eq : code = (Standard.polynomialCode : Set Binary) := by
  have hs : generator = Standard.poly := by
    funext i j
    simp [generator,Standard.poly]
  rw [code,hs]
  rfl

theorem coordinate (b : ℤ) (c : Binary) (z : Fin 24 → ℤ) (i : Fin 24) :
    leechPoint b c z i = (4*(z i:ℝ) + 2*((c i).val:ℝ) + (b:ℝ)) / sqrt 8 := by
  change (sqrt 8)⁻¹ * (leechNum b c z i:ℝ) = _
  rw [leechNum_at]
  simp [bits,div_eq_inv_mul]

theorem leech_eq : leech = (Standard.Λ : Set E) := by
  rw [Standard.standard_set]
  ext x
  simp only [leech,code_eq,Leech,Set.mem_setOf_eq,SetLike.mem_coe,tot_eq]
  constructor
  · rintro ⟨c,b,z,hc,hb,hz,hx⟩
    exact ⟨c,b,z,hc,hb,hz,PiLp.ext fun i => (hx i).trans (coordinate b c z i).symm⟩
  rintro ⟨c,b,z,hc,hb,hz,rfl⟩
  exact ⟨c,b,z,hc,hb,hz,coordinate b c z⟩

theorem radii (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Radii L (packingRadius L) (coveringRadius L) := by
  refine ⟨packing_pos L,packing_spec L,⟨?_,?_⟩,?_⟩
  · intro p
    simpa only [dist_eq_norm] using covering_le.mp (le_refl (coveringRadius L)) p
  · intro a ha
    exact covering_le.mpr (fun p => by simpa only [dist_eq_norm] using ha p)
  obtain ⟨p,hp⟩ := (covering_spec L).1
  refine ⟨p,?_⟩
  intro v hv
  rw [← hp,dist_eq_norm]
  exact (nearest_spec L p).2 ⟨v,hv,rfl⟩

theorem image_iff {f : E → E} (hf : Function.Bijective f) (L : Submodule ℤ E) :
    f '' leech = (L : Set E) ↔ ∀ x, x ∈ Standard.Λ ↔ f x ∈ L := by
  rw [leech_eq]
  constructor
  · intro he x
    change x ∈ Standard.Λ ↔ f x ∈ (L : Set E)
    rw [← he]
    refine ⟨fun hx => ⟨x,hx,rfl⟩,?_⟩
    rintro ⟨z,hz,hzx⟩
    rwa [← hf.1 hzx]
  intro h
  ext z
  obtain ⟨x,rfl⟩ := hf.2 z
  constructor
  · rintro ⟨z,hz,hzx⟩
    rw [← hzx]
    exact (h z).mp hz
  exact fun hx => ⟨x,(h x).mpr hx,rfl⟩

theorem similarity {a : ℝ} (ha : 0 < a) (U : E ≃ₗᵢ[ℝ] E) :
    Function.Bijective (fun x => a • U x) := by
  constructor
  · intro x y he
    apply U.injective
    simpa only [inv_smul_smul₀ ha.ne'] using congrArg (fun z : E => a⁻¹ • z) he
  intro y
  exact ⟨U.symm (a⁻¹ • y),by simp only [U.apply_symm_apply,smul_inv_smul₀ ha.ne']⟩

theorem theorem_A : A := by
  constructor
  · refine ⟨Standard.Λ,⟨inferInstance,IsZLattice.span_top (K := ℝ)⟩,leech_eq.symm,?_⟩
    simpa only [standard_radii.1,standard_radii.2] using radii Standard.Λ
  intro L hL
  letI : DiscreteTopology L := hL.1
  letI : IsZLattice ℝ L := ⟨hL.2⟩
  obtain ⟨hb,he⟩ := Packing.theorem_A L
  refine ⟨_,_,radii L,hb,he.trans ?_⟩
  constructor
  · rintro ⟨a,ha,U,h⟩
    exact ⟨a,ha,U,(image_iff (similarity ha U) L).mpr h⟩
  rintro ⟨a,ha,U,h⟩
  exact ⟨a,ha,U,(image_iff (similarity ha U) L).mp h⟩

end
end Leech24.Specification
