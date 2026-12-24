import Leech24.PhaseIdentities

/-!
# Two surviving terms of opposite sign in the second sum
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Representatives

def witness := r + (basisVec 3 + basisVec 5)

def u₁ : lifts.gamma :=
  ⟨witness,radicalPoint,(lifts.mem_radical _).mp (by rw [radical];simp),
    _,pair_grid 3 5,by change witness = lift _ + _;rw [lift_r];rfl⟩

def u₀ : lifts.gamma := ⟨0,lifts.base_subset grid_even grid.zero_mem⟩

theorem pairings :
    ⟪witness+witness,a⟫ = 2 ∧ ⟪witness+witness,b⟫ = 0 ∧
    ⟪witness+witness,c⟫ = 1 ∧ ⟪witness+witness,d⟫ = 1 := by
  simp (config := {decide := true}) [witness,r,a,b,c,d,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axes]
  norm_num

theorem survives : Dual lattice (u₁.val+u₁.val) := by
  intro v hv
  obtain ⟨x,z,hz,rfl⟩ := full v hv
  rw [inner_add_right]
  refine integral.add ?_ (grid_even.self_dual_subset (lifts.gamma_double u₁.property) _ hz)
  change integral ⟪witness+witness,rep x⟫
  obtain ⟨ha,hb,hc,hd⟩ := pairings
  simp only [rep,inner_add_right,real_inner_smul_right,ha,hb,hc,hd]
  exact ⟨2*(x.1.val:ℤ)+x.2.2.1.val+x.2.2.2.val,by push_cast;ring⟩

theorem negative : phase ⟪k₀.val,u₁.val⟫ = -1 := by
  have he : ⟪k₀.val,u₁.val⟫ = 1/2 := by
    change ⟪basisVec 3,witness⟫ = _
    simp (config := {decide := true}) [witness,inner_add_right,r_dot,axes]
    norm_num
  rw [he,phase,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem binary_phase (u : lifts.gamma) :
    phase ⟪k₀.val,u.val⟫ = 1 ∨ phase ⟪k₀.val,u.val⟫ = -1 := by
  rw [← sq_eq_one_iff,sq,← phase_add,← inner_add_right,phase_eq_one]
  exact k₀.property _ (lifts.gamma_double u.property)

def massTerm := restricted lattice lifts (primalWeight coord Z)

theorem at_zero : 0 < massTerm u₀ ∧ phase ⟪k₀.val,u₀.val⟫ = 1 := by
  have hd : Dual lattice (u₀.val+u₀.val) := by
    intro x _
    exact ⟨0,by simp [u₀]⟩
  rw [massTerm,restricted,if_pos hd]
  exact ⟨primal_pos _ _ _,by simp [u₀]⟩

theorem at_witness : 0 < massTerm u₁ ∧ phase ⟪k₀.val,u₁.val⟫ = -1 := by
  rw [massTerm,restricted,if_pos survives]
  exact ⟨primal_pos _ _ _,negative⟩

end
end Leech24.PhaseTest
