import Leech24.KernelCauchy
import Leech24.ShellTight

/-!
# All even directional moments through degree ten
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

open Zonal

def mom (h : Golay C) (u : Space) (k : ℕ) := ∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^k

def powSum (h : Golay C) (u : Space) (k : ℕ) := ∑ x ∈ sphere h 4, ⟪x,u⟫^k

theorem mom_raw (h : Golay C) {u : Space} (hu : q u = 1) {k : ℕ} (he : energy h k = 0) :
    (∑ x ∈ sphere h 4, raw ⟪unitPt x,u⟫ k) = 0 := by
  have hh := kernel_vanish (sphere h 4) unitPt (fun _ hx => unit_q hx) k he hu
  simp only [kernel,← Finset.sum_div] at hh
  exact (div_eq_zero_iff.mp hh).resolve_right (raw_pos _).ne'

theorem mom_unit (h : Golay C) {u : Space} (hu : q u = 1) :
    mom h u 2 = 32760 / 2^2 ∧
    mom h u 4 = 15120 / 2^4 ∧
    mom h u 6 = 10800 / 2^6 ∧
    mom h u 8 = 10080 / 2^8 ∧
    mom h u 10 = 11340 / 2^10 := by
  obtain ⟨hn,h2,h4,h6,h8,h10⟩ := energy_tight h
  have r2 := mom_raw h hu h2
  have r4 := mom_raw h hu h4
  have r6 := mom_raw h hu h6
  have r8 := mom_raw h hu h8
  have r10 := mom_raw h hu h10
  simp only [raw2,raw4,raw6,raw8,raw10,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hn,Nat.cast_ofNat] at r2 r4 r6 r8 r10
  unfold mom
  have m2 : (∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^2) = 32760 / 2^2 := by
    linarith only [r2]
  have m4 : (∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^4) = 15120 / 2^4 := by
    linarith only [r4,m2]
  have m6 : (∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^6) = 10800 / 2^6 := by
    linarith only [r6,m2,m4]
  have m8 : (∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^8) = 10080 / 2^8 := by
    linarith only [r8,m2,m4,m6]
  have m10 : (∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^10) = 11340 / 2^10 := by
    linarith only [r10,m2,m4,m6,m8]
  exact ⟨m2,m4,m6,m8,m10⟩

theorem mom_scale (h : Golay C) {u v : Space} (hv : u = ‖u‖ • v) (k : ℕ) :
    powSum h u k = (2*‖u‖)^k * mom h v k := by
  rw [powSum,mom,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_pow]
  congr 1
  conv => lhs; rw [hv,real_inner_smul_right]
  rw [unitPt,real_inner_smul_left]
  ring

theorem even_moments (h : Golay C) (u : Space) :
    powSum h u 2 = 32760 * q u ^ 1 ∧
    powSum h u 4 = 15120 * q u ^ 2 ∧
    powSum h u 6 = 10800 * q u ^ 3 ∧
    powSum h u 8 = 10080 * q u ^ 4 ∧
    powSum h u 10 = 11340 * q u ^ 5 := by
  by_cases hu : u = 0
  · subst u; norm_num [powSum]
  let v := ‖u‖⁻¹ • u
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv : u = ‖u‖ • v := by unfold v; rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  have hh : q v = 1 := by
    unfold v; rw [q_smul,q]; field_simp
  obtain ⟨h2,h4,h6,h8,h10⟩ := mom_unit h hh
  simp only [mom_scale h hv,h2,h4,h6,h8,h10,q]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end Shell

end
end Leech24.Frame
