import Leech24.PhaseWitness

/-!
# A pair of opposite Walsh factors in the first transform
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

def freq (i : Ax) : Frequencies grid :=
  ⟨basisVec 3 + basisVec i,grid_even.self_dual_subset (pair_grid _ _)⟩

def walsh (i : Ax) := lifts.asPhase grid_even (freq i).property
def both : H := (1,1,0)

theorem lift_both : lift both = a+b := by
  simp only [lift,both,ZMod.val_one,ZMod.val_zero,Nat.cast_zero,Nat.cast_one,
    zero_smul,one_smul,add_zero]

theorem both_sign : (walsh 7).f both = -1 := by
  change phase (q (lift both) + ⟪basisVec 3+basisVec 7,lift both⟫) = _
  refine Eq.trans (phase_period (t := ⟪k₀.val,u₁.val⟫) ?_) negative
  change integral (_ - ⟪basisVec 3,witness⟫)
  refine ⟨2,?_⟩
  rw [lift_both,q,← real_inner_self_eq_norm_sq]
  simp (config := {decide := true}) [witness,r,a,b,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axes]
  norm_num

theorem freq_shift (e : H) : (walsh 1).f e = (walsh 7).f e * (walsh 7).B e both := by
  change phase (q (lift e)+⟪basisVec 3+basisVec 1,lift e⟫) =
    phase (q (lift e)+⟪basisVec 3+basisVec 7,lift e⟫) * phase (2*⟪lift e,lift both⟫)
  rw [← phase_add,lift_both]
  apply phase_period
  refine ⟨-3*(e.1.val:ℤ)-e.2.1.val-2*e.2.2.val,?_⟩
  simp (config := {decide := true}) [lift,r,a,b,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axes]
  ring

theorem opposite_walsh : (walsh 1).avg = -(walsh 7).avg := by
  have hh (e : H) : (walsh 7).f (e+both) = -(walsh 1).f e := by
    rw [(walsh 7).polar,both_sign,freq_shift]
    ring
  have ht := sum_shift (walsh 7).f both
  simp_rw [hh] at ht
  rw [Finset.sum_neg_distrib] at ht
  unfold QuadraticPhase.avg
  rw [← ht,neg_div,neg_neg]

theorem freq_allowed : Representatives.allowed lifts (freq 1).val := by
  intro e he
  have hr := (lifts.mem_radical _).mpr he
  rw [radical,mem_insert,mem_singleton] at hr
  change integral (q (lift e)+⟪basisVec 3 + basisVec 1,lift e⟫)
  rcases hr with rfl|rfl
  · exact ⟨0,by simp [lift_zero]⟩
  refine ⟨1,?_⟩
  rw [lift_r,r_norm,inner_add_left,r_dot]
  simp (config := {decide := true}) [r,inner_add_right,real_inner_smul_right,axes]
  norm_num

theorem ratio (k : Frequencies grid) :
    Fintype.card H = (lifts.asPhase grid_even k.property).radical.card * 2 ^ (2 * 1) := by
  rw [lifts.radical_eq,radical_size,count.2]
  norm_num

end
end Leech24.PhaseTest
