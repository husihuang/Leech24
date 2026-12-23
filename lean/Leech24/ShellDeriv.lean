import Leech24.MinimalMean

/-!
# Polarizing the directional moments of the minimal shell
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}

def radialCoeff : ℕ → ℝ
  | 0 => 1
  | k+1 => ((2:ℝ)*k+1)/(2*k+24) * radialCoeff k

theorem uniform_even (v : Space) (k : ℕ) :
    uniformMoment v (2*k) = radialCoeff k * q v^k := by
  induction k with
  | zero => simp [radialCoeff,uniformMoment]
  | succ k ih =>
    rw [Nat.mul_succ,uniformMoment,ih,radialCoeff]
    push_cast
    ring

theorem dInner (x v w : Space) :
    HasDerivAt (fun t : ℝ => ⟪x,v + t • w⟫) ⟪x,w⟫ 0 := by
  simp only [inner_add_right,real_inner_smul_right]
  exact (hasDerivAt_mul_const _).const_add _

theorem dQ (v w : Space) :
    HasDerivAt (fun t : ℝ => q (v + t • w)) (2 * ⟪v,w⟫) 0 := by
  simp only [q_add,q_smul,real_inner_smul_right]
  have hd := (((hasDerivAt_mul_const (x := (0:ℝ)) ⟪v,w⟫).const_mul 2).const_add (q v)).add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (q w))
  simpa using hd

theorem dPower (v w : Space) (n : ℕ) :
    HasDerivAt (fun t : ℝ => power (v+t • w) n)
      ((n:ℝ) * avg (fun x => ⟪x,w⟫ * ⟪x,v⟫^(n-1))) 0 := by
  rw [← avg_mul]
  unfold power
  apply deriv_avg
  intro x
  convert (dInner x v w).fun_pow n using 1
  simp only [zero_smul,add_zero]; ring

theorem shell_first (v w : Space) (k : ℕ) (hk : k ≤ 4) :
    (2*(k:ℝ)+24) * avg (fun x => ⟪x,w⟫ * ⟪x,v⟫^(2*k+1)) =
    (2*(k:ℝ)+1) * ⟪w,v⟫ * power v (2*k) := by
  have hh := dPower v w (2*(k+1))
  simp_rw [power_even _ _ (show k+1 ≤ 5 by omega),uniform_even] at hh
  have hu := hh.unique (((dQ v w).fun_pow (k+1)).const_mul (radialCoeff (k+1)))
  rw [radialCoeff,show 2*(k+1)-1 = 2*k+1 by omega,zero_smul,add_zero,
    Nat.add_sub_cancel,real_inner_comm w v] at hu
  rw [power_even _ _ (by omega),uniform_even]
  push_cast at hu
  field_simp at hu
  linear_combination hu

end
end Leech24.Rigidity
