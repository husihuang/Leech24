import Leech24.DiagonalBilinear

/-!
# An integration-by-parts recurrence for arbitrary diagonal quadratics
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

theorem linear_pair (v x y : Space) :
    Rule v 2 (fun t => ⟪t,x⟫ * ⟪t,y⟫) (fun t => ⟪v,x⟫*⟪t,y⟫ + ⟪t,x⟫*⟪v,y⟫) := by
  have hh := Rule.mul (linear_rule v x) (linear_rule v y)
  exact hh

theorem quadratic_rule (b : OB) (d : Ax → ℝ) (i : Ax) :
    Rule (b i) 2 (quad b d) (fun x => 2*d i*⟪x,b i⟫) := by
  have hh := Rule.sum univ (n := 2) (w := b i)
    (f := fun j x => ⟪x,d j • b j⟫ * ⟪x,b j⟫)
    (g := fun j x => ⟪b i,d j • b j⟫ * ⟪x,b j⟫ + ⟪x,d j • b j⟫ * ⟪b i,b j⟫)
    (fun j _ => linear_pair (b i) (d j • b j) (b j))
  refine hh.congr (fun x => ?_) (fun x => ?_)
  · simp only [real_inner_smul_right,quad,sq,mul_assoc]
  simp [real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,mul_ite,ite_mul,
    sum_add_distrib]
  ring

def insAxis (b : OB) (d : Ax → ℝ) (k : ℕ) (i : Ax) :=
  avg (fun x => ⟪x,b i⟫^2 * quad b d x ^ k)

def momentQ (b : OB) (d : Ax → ℝ) (k : ℕ) :=
  avg (fun x => quad b d x ^ k)

def mixedQ (b : OB) (d r : Ax → ℝ) (k : ℕ) :=
  avg (fun x => quad b r x * quad b d x ^ k)

theorem ins_step (b : OB) (d : Ax → ℝ) (i : Ax) (hk : k ≤ 4) :
    (2*(k:ℝ)+24) * insAxis b d k i =
      momentQ b d k + 2*k*d i * insAxis b d (k-1) i := by
  have hh := (((quadratic_rule b d i).pow k).mul (linear_rule (b i) (b i))).evaluate hk
  have hl (x) : ⟪x,b i⟫ * (quad b d x ^ k * ⟪x,b i⟫) = ⟪x,b i⟫^2 * quad b d x^k := by ring
  have hr (x) : (k:ℝ) * quad b d x ^ (k-1) * (2 * d i * ⟪x,b i⟫) * ⟪x,b i⟫ +
      quad b d x ^ k * ⟪b i,b i⟫ =
      quad b d x ^ k + 2*k*d i * (⟪x,b i⟫^2 * quad b d x^(k-1)) := by
    rw [orthonormal_iff_ite.mp b.orthonormal,if_pos rfl]; ring
  simp_rw [hl,hr] at hh
  rw [avg_add,avg_mul (2*k*d i)] at hh
  exact hh

theorem mixed_sum (b : OB) (d r : Ax → ℝ) (k : ℕ) :
    mixedQ b d r k = ∑ i, r i * insAxis b d k i := by
  unfold mixedQ
  simp only [show ∀ x, quad b r x = ∑ i, r i * ⟪x,b i⟫^2 from fun _ => rfl,
    sum_mul,mul_assoc]
  rw [avg_sum univ (fun i x => r i * (⟪x,b i⟫^2 * quad b d x^k))]
  exact sum_congr rfl (fun _ _ => avg_mul _ _)

theorem mixed_step (b : OB) (d r : Ax → ℝ) (hk : k ≤ 4) :
    (2*(k:ℝ)+24) * mixedQ b d r k =
    (∑ i, r i)*momentQ b d k + 2*k * mixedQ b d (fun i => r i*d i) (k-1) := by
  rw [mixed_sum,mixed_sum,mul_sum,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,ins_step b d i hk]
  ring

end
end Leech24.Symmetry
