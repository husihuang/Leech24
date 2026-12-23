import Leech24.BasicSkew

/-!
# Integration by parts in the direction of a null axis
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

def mixedAxis (b : OB) (d : Ax → ℝ) (i : Ax) (k j : ℕ) :=
  avg (fun x => (⟪x,b i⟫^2)^k * quad b d x^j)

theorem mixedAxis_step (b : OB) (hi : d i = 0) (hk : k+j ≤ 4) :
    (24+2*(k:ℝ)+2*j) * mixedAxis b d i (k+1) j =
      (2*(k:ℝ)+1) * mixedAxis b d i k j := by
  have hh := (((linear_rule (b i) (b i)).pow (2*k+1)).mul ((quadratic_rule b d i).pow j))
  rw [show 1*(2*k+1)+2*j = 2*(k+j)+1 by omega] at hh
  have ht := hh.evaluate hk
  have he (x : Space) : ⟪x,b i⟫ * (⟪x,b i⟫^(2*k+1) * quad b d x^j) =
      (⟪x,b i⟫^2)^(k+1) * quad b d x^j := by
    rw [pow_succ,pow_mul,pow_succ]; ring
  simp only [he,hi,mul_zero,zero_mul,add_zero,show ⟪b i,b i⟫ = (1:ℝ) by
    rw [orthonormal_iff_ite.mp b.orthonormal,if_pos rfl],mul_one,Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at ht
  have he' (x : Space) : (2*(k:ℝ)+1) * ⟪x,b i⟫^(2*k) * quad b d x^j =
      (2*(k:ℝ)+1) * ((⟪x,b i⟫^2)^k * quad b d x^j) := by rw [pow_mul,mul_assoc]
  simp_rw [he'] at ht
  rw [avg_mul] at ht
  unfold mixedAxis
  linarith only [ht]

def axisCoeff (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (2*(k:ℚ)+1)/(24+2*k+2*j)*axisCoeff j k

theorem mixedAxis_eval (b : OB) (hi : d i = 0) (hk : k+j ≤ 5) :
    mixedAxis b d i k j = (axisCoeff j k:ℝ)*momentQ b d j := by
  induction k with
  | zero => simp [mixedAxis,axisCoeff,momentQ]
  | succ k ih =>
    have hh := mixedAxis_step b hi (show k+j ≤ 4 by omega)
    rw [ih (by omega)] at hh
    rw [axisCoeff]
    push_cast
    have hp : 0 < 24+2*(k:ℝ)+2*j := by positivity
    apply mul_left_cancel₀ hp.ne'
    rw [hh]
    field_simp

end
end Leech24.Rigidity
