import Leech24.NearOrbitDomain

/-!
# Relaxed covering bound. Passing from the competitor lattice to the unit covering scale
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

open scoped Pointwise

def unitFactor : ℝ := (Real.sqrt 2)⁻¹

theorem unit_pos : 0 < unitFactor := by unfold unitFactor; positivity

theorem unit_sq : unitFactor ^ 2 = 1/2 := by
  rw [unitFactor,inv_pow,Real.sq_sqrt (by norm_num),one_div]

theorem unit_pow : unitFactor ^ 24 = 1/4096 := by
  rw [show 24 = 2*12 by decide,pow_mul,unit_sq]
  norm_num

def mini (w : Node → Space) := fun k => unitFactor • w k

theorem mini_ind (h : AffineIndependent ℝ w) : AffineIndependent ℝ (mini w) :=
  AffineIndependent.smul ℝ (a := Units.mk0 unitFactor unit_pos.ne') h

theorem mini_sub (w : Node → Space) (i j : Node) : mini w j - mini w i = unitFactor • (w j-w i) :=
  (smul_sub _ _ _).symm

theorem mini_q (w : Node → Space) (i j : Node) : q (mini w j-mini w i) = q (w j-w i)/2 := by
  rw [mini_sub,q_smul,unit_sq,one_div,inv_mul_eq_div]

theorem mini_len (w : Node → Space) (i j : Node) :
    Real.sqrt (q (w j-w i)/2) = ‖mini w j-mini w i‖ := by
  rw [← mini_q,q,Real.sqrt_sq (norm_nonneg _)]

theorem mini_bary (w : Node → Space) (p : Nodes) :
    bary (mini w) p = unitFactor • bary w p := by
  unfold mini bary
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem mini_inside (w : Node → Space) : inside (mini w) = unitFactor • inside w := by
  ext x
  constructor
  · rintro ⟨p,hp,ht,rfl⟩
    exact ⟨bary w p,⟨p,hp,ht,rfl⟩,(mini_bary w p).symm⟩
  · rintro ⟨x,⟨p,hp,ht,rfl⟩,rfl⟩
    exact ⟨p,hp,ht,mini_bary w p⟩

theorem mini_vol (w : Node → Space) :
    4096 * volume.real (inside (mini w)) = volume.real (inside w) := by
  rw [mini_inside,measureReal_def,Measure.addHaar_smul_of_nonneg _ unit_pos.le,
    show finrank ℝ Space = 24 by simp [Space,Ax],unit_pow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num),measureReal_def]
  ring

theorem mini_total [DiscreteTopology L] [IsZLattice ℝ L] (hc : CoversSq (L : Set Space) 2.000001) :
    4096 * ∑ k : Orbit L, volume.real (inside (mini (sites k))) = ZLattice.covolume L := by
  rw [Finset.mul_sum]
  simp only [mini_vol]
  exact volume_orbits hc

theorem orbit_exists [DiscreteTopology L] [IsZLattice ℝ L] (hc : CoversSq (L : Set Space) 2.000001) :
    Nonempty (Orbit L) := by
  by_contra! hn
  apply ZLattice.covolume_ne_zero L volume
  rw [← volume_orbits hc]
  simp

end
end Leech24.Tiling.Near
