import Leech24.ShellDeriv

/-!
# Finite spherical integration by parts with polynomial insertions
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}

def defect (w : Space) (A : ℝ) (n : ℕ) (f g : Space → ℝ) (v x : Space) :=
  (A*⟪x,w⟫*f x - g x) * ⟪x,v⟫^n - (n:ℝ)*⟪w,v⟫*f x*⟪x,v⟫^(n-1)

def IP (w : Space) (A : ℝ) (n : ℕ) (f g : Space → ℝ) :=
  ∀ v, avg (defect w A n f g v) = 0

theorem initial (w : Space) (k : ℕ) (hk : k ≤ 4) :
    IP w (2*(k:ℝ)+24) (2*k+1) (fun _ => 1) (fun _ => 0) := by
  intro v
  unfold defect
  simp only [mul_one,sub_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one,mul_assoc (2*(k:ℝ)+24)]
  rw [avg_sub,avg_mul,avg_mul,shell_first v w k hk]
  exact sub_self _

theorem derivative_defect (w v a x : Space) (A : ℝ) (n : ℕ) (f g : Space → ℝ) :
    HasDerivAt (fun t : ℝ => defect w A (n+1) f g (v+t • a) x)
      (((n:ℝ)+1) * defect w A n (fun z => f z * ⟪z,a⟫)
        (fun z => g z * ⟪z,a⟫ + f z * ⟪w,a⟫) v x) 0 := by
  have h := dInner x v a
  have h₁ := (h.fun_pow (n+1)).const_mul (A*⟪x,w⟫*f x - g x)
  have h₂ := (((dInner w v a).const_mul ((n+1:ℕ):ℝ)).mul_const (f x)).mul (h.fun_pow n)
  simp only [defect,Nat.add_sub_cancel]
  convert h₁.sub h₂ using 1
  simp only [zero_smul,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

theorem IP.insert (h : IP w A (n+1) f g) (a : Space) :
    IP w A n (fun z => f z * ⟪z,a⟫) (fun z => g z * ⟪z,a⟫ + f z * ⟪w,a⟫) := by
  intro v
  have hd := deriv_avg (h := fun t => defect w A (n+1) f g (v+t • a))
    (g := fun x => ((n:ℝ)+1) * defect w A n (fun z => f z * ⟪z,a⟫)
      (fun z => g z * ⟪z,a⟫ + f z * ⟪w,a⟫) v x)
    (fun x => derivative_defect w v a x A n f g)
  simp_rw [h _,avg_mul] at hd
  exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const _ _))).resolve_left (by positivity)

theorem IP.final (h : IP w A 0 f g) :
    A * avg (fun x => ⟪x,w⟫*f x) = avg g := by
  have he := h 0
  unfold defect at he
  simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,sub_zero,mul_assoc] at he
  rw [avg_sub,avg_mul] at he
  exact sub_eq_zero.mp he

end
end Leech24.Rigidity
