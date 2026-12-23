import Leech24.GolayPolynomial
import Leech24.RadicalLattice

/-!
# The exact half-word code of the coordinate construction
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : Submodule (ZMod 2) Word} {c d : Word} {z v w : ZVec}

theorem half_one_frac (z : ZVec) : half 1 ≠ iv z := by
  intro he
  have h : (1:Word) = 0 := half_unique (z := z) (by rw [half_zero,sub_zero,he])
  exact one_ne_zero h

theorem mixed_cosets (c d : Word) (z v : ZVec) :
    half c + iv z ≠ quarter 0 + half d + iv v := by
  intro he
  have hd : quarter 0 + quarter 0 = half 1 := by simp [quarter_double]
  apply half_one_frac (bits c+(z+z)-(bits d+(v+v)))
  rw [map_sub,map_add,map_add,map_add,map_add,← half_double,← half_double,← hd]
  rw [← add_add_add_comm,← add_add_add_comm (half d) (iv v) (half d) (iv v),he]
  abel

theorem Golay.half_iff (hC : Golay C) :
    half c + iv z ∈ hC.halfLattice ↔ c ∈ C ∧ 2 ∣ tot z := by
  constructor
  · rintro (⟨d,hd,v,hv,he⟩ | ⟨d,_,v,_,he⟩)
    · have h := half_rep_unique (v := 0) (he ▸ by simp : half c + iv z - (half d + iv v) = iv 0)
      subst d
      have := iv_injective (add_left_cancel he)
      exact ⟨hd,this.symm ▸ hv⟩
    · exact (mixed_cosets c d z v he).elim
  · exact fun ⟨hc,hz⟩ => Or.inl ⟨c,hc,z,hz,rfl⟩

theorem Golay.exact_grid (hC : Golay C) : ExactGrid hC.halfLattice := by
  intro z
  simpa using (hC.half_iff (c := 0) (z := z))

theorem Golay.recovery (hC : Golay C) : code hC.halfLattice = C := by
  ext c
  rw [mem_code]
  exact ⟨fun ⟨_,h⟩ => (hC.half_iff.mp h).1,fun h => ⟨0,hC.half_iff.mpr ⟨h,by simp⟩⟩⟩

theorem Golay.recovered_good (hC : Golay C) : GoodCode hC.halfLattice := by
  constructor
  · unfold DistanceEight; rw [hC.recovery]; exact hC.dist
  · unfold SelfOrth; rw [hC.recovery]; exact fun _ hc _ hd => hC.orth hc hd
  · rw [hC.recovery,hC.size]
  · rw [hC.recovery]; exact hC.one

end
end Leech24.Frame
