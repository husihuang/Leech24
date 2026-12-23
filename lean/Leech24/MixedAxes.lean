import Leech24.InsertionRule

/-!
# The two-axis recurrence for orthogonal directions
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {m j₀ : ℕ} {u : Space}

def mix (w v : Space) (n m : ℕ) :=
  avg (fun x => ⟪x,w⟫^n * ⟪x,v⟫^m)

theorem mix_step (ho : ⟪v,w⟫ = 0) (he : n + m = 2*k+1) (hu : k ≤ 4) :
    mix w v n (m+1) = ((m:ℝ)*q v/(2*k+24)) * mix w v n (m-1) := by
  have hh := ((linear_rule v w).pow n).mul ((linear_rule v v).pow m)
  rw [one_mul,one_mul,he] at hh
  have hs := hh.evaluate hu
  have hl (x : Space) : ⟪x,v⟫ * (⟪x,w⟫^n * ⟪x,v⟫^m) =
      ⟪x,w⟫^n * ⟪x,v⟫^(m+1) := by ring
  have hr (x : Space) : (n:ℝ) * ⟪x,w⟫^(n-1) * ⟪v,w⟫ * ⟪x,v⟫^m +
      ⟪x,w⟫^n * (m * ⟪x,v⟫^(m-1) * ⟪v,v⟫) =
      ((m:ℝ)*q v) * (⟪x,w⟫^n * ⟪x,v⟫^(m-1)) := by
    rw [ho,real_inner_self_eq_norm_sq,q]; ring
  simp_rw [hl,hr] at hs
  rw [avg_mul ((m:ℝ)*q v)] at hs
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  exact hs

def mixedConst (n : ℕ) : ℕ → ℝ
  | 0 => radialCoeff n
  | m+1 => ((2:ℝ)*m + 1)/(2*(n+m)+24) * mixedConst n m

theorem mix_even (ho : ⟪v,w⟫ = 0) (hu : n+m ≤ 5) :
    mix w v (2*n) (2*m) = mixedConst n m * q w^n * q v^m := by
  induction m with
  | zero =>
    simp only [mix,mul_zero,pow_zero,mul_one,mixedConst]
    exact (power_even w n (by omega)).trans (uniform_even w n)
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,mix_step ho (k := n+m) (by omega) (by omega),
      Nat.add_sub_cancel,ih (by omega),mixedConst]
    push_cast; ring

theorem mix_odd (ho : ⟪v,w⟫ = 0) (hu : n+m ≤ 4) :
    mix w v (2*n+1) (2*m+1) = 0 := by
  induction m with
  | zero =>
    rw [mix_step ho (k := n) (by omega) (by omega)]
    simp
  | succ m ih =>
    rw [mix_step ho (k := n+(m+1)) (by omega) (by omega),
      show 2*(m+1)-1 = 2*m+1 by omega,ih (by omega),mul_zero]

end
end Leech24.Rigidity
