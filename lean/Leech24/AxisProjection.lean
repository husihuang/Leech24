import Leech24.BlockMoment

/-!
# Mixed moments of a projection and an individual axis
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}

theorem axis_equal (b : OrthonormalBasis Ax ℝ Space) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ≤ 4) : oneAxis b s k i = oneAxis b s k j := by
  induction k with
  | zero =>
    have h : 2*(0:ℝ)+24 ≠ 0 := by norm_num
    apply mul_left_cancel₀ h
    have hx := axis_step b s i hk
    have hy := axis_step b s j hk
    norm_num at hx hy ⊢; linarith only [hx,hy]
  | succ k ih =>
    apply mul_left_cancel₀ (show (2:ℝ)*((k+1:ℕ):ℝ)+24 ≠ 0 by positivity)
    rw [axis_step _ _ _ hk,axis_step _ _ _ hk,flag,flag,if_pos hi,if_pos hj,
      Nat.add_sub_cancel,ih (by omega)]

theorem axis_share (b : OrthonormalBasis Ax ℝ Space) (hi : i ∈ s) (hk : k ≤ 4) :
    (s.card:ℝ) * oneAxis b s k i = momentZ b s (k+1) := by
  rw [← axis_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun j hj => axis_equal b hi hj hk

theorem axis_moment (b : OrthonormalBasis Ax ℝ Space) (s : Finset Ax) (i : Ax) (hk : k ≤ 4) :
    (s.card:ℝ)*(2*(k:ℝ)+24) * oneAxis b s k i =
      (s.card+2*(k:ℝ)*flag s i) * momentZ b s k := by
  rw [mul_assoc,axis_step b s i hk]
  by_cases hi : i ∈ s
  · cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      linear_combination (2*((k+1:ℕ):ℝ)*flag s i) * axis_share b hi (show k ≤ 4 by omega)
  · simp [flag,hi]

def betaM (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (l+2*k)/(24+2*k) * betaM l k

theorem moment_eval (b : OrthonormalBasis Ax ℝ Space) (hs : s.Nonempty) (hk : k ≤ 5) :
    momentZ b s k = betaM s.card k := by
  induction k with
  | zero => simp [momentZ,betaM,avg_const]
  | succ k ih =>
    obtain ⟨i,hi⟩ := hs
    have hl : k ≤ 4 := by omega
    have he := axis_moment b s i hl
    rw [mul_comm (s.card:ℝ),mul_assoc,axis_share b hi hl,flag,if_pos hi,mul_one,ih (by omega)] at he
    rw [betaM,← mul_div_right_comm,eq_div_iff (by positivity)]
    linarith only [he]

end
end Leech24.Rigidity
