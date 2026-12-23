import Leech24.RadiusTests
import Leech24.VolumeChange

/-!
# The two radii under similarities
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Voronoi
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {x p : Space} {a r R : ℝ}

variable {M : Submodule ℤ Space} [DiscreteTopology M] [IsZLattice ℝ M]
  {P : Space ≃L[ℝ] Space}

def IsLeech (L : Submodule ℤ Space) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ Standard.Λ ↔ a • U x ∈ L

theorem packing_change (ha : 0 < a) (h : ∀ x, x ∈ M ↔ P x ∈ L)
    (hs : ∀ x, ‖P x‖ = a * ‖x‖) :
    packingRadius L = a * packingRadius M := by
  apply le_antisymm
  · obtain ⟨x,hx,hn,he⟩ := (packing_spec M).1
    have hh := packing_le ((h _).mp hx) (fun e => hn (P.injective (e.trans (map_zero P).symm)))
    rw [hs,he] at hh
    linarith only [hh]
  apply packing_ge.mpr
  intro y hy hn
  obtain ⟨x,rfl⟩ := P.surjective y
  have hh := packing_le ((h x).mpr hy) (fun e => hn (by rw [e,map_zero]))
  rw [hs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh ha.le

theorem covering_change (ha : 0 < a) (h : ∀ x, x ∈ M ↔ P x ∈ L)
    (hs : ∀ x, ‖P x‖ = a * ‖x‖) :
    coveringRadius L = a * coveringRadius M := by
  apply le_antisymm
  · apply covering_le.mpr
    intro y
    obtain ⟨p,rfl⟩ := P.surjective y
    obtain ⟨x,hx,he⟩ := (covering_le.mp (le_refl (coveringRadius M))) p
    exact ⟨P x,(h x).mp hx,by rw [← map_sub,hs]; exact mul_le_mul_of_nonneg_left he ha.le⟩
  rw [mul_comm,← le_div_iff₀ ha]
  apply covering_le.mpr
  intro p
  obtain ⟨y,hy,he⟩ := (covering_le.mp (le_refl (coveringRadius L))) (P p)
  obtain ⟨x,rfl⟩ := P.surjective y
  rw [← map_sub,hs] at he
  exact ⟨x,(h x).mpr hy,by rw [le_div_iff₀ ha,mul_comm]; exact he⟩

theorem ratio_of_similar (h : IsLeech L) : ratio L = Real.sqrt 2 := by
  obtain ⟨a,ha,U,hu⟩ := h
  let P := U.toContinuousLinearEquiv.trans (dilate Space a ha.ne')
  have hi : ∀ x, x ∈ Standard.Λ ↔ P x ∈ L := hu
  have hs (x) : ‖P x‖ = a * ‖x‖ := by
    change ‖a • U x‖ = _
    rw [norm_smul,Real.norm_of_nonneg ha.le,U.norm_map]
  rw [ratio,covering_change ha hi hs,packing_change ha hi hs,
    standard_radii.1,standard_radii.2,mul_one,mul_div_cancel_left₀ _ ha.ne']

end
end Leech24.Packing
