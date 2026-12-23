import Leech24.CenteredProducts

/-!
# Exchangeability and the marginal conditions on the diagonal entries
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

variable {X : Ax → Aut → ℝ}

def diagonals (H : Bil) (u : OB) (i : Ax) := valQ H (u i)
def Balanced (X : Ax → Aut → ℝ) := ∀ g, ∑ i, X i g = 0

theorem sum_inner_axis (u : OB) (x : Space) : ∑ i, ⟪u i,x⟫^2 = q x := by
  have hh := quad_one u x
  simp only [quad,one_mul] at hh
  rw [← hh]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm]

theorem trace_diagonals (b u : OB) (d : Ax → ℝ) (g : Aut) :
    ∑ i, diagonals (bil b d) u i g = ∑ i, d i := by
  simp only [diagonals,valQ_eq,quad]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  change d i * (∑ j, ⟪(u.map g.val) j,b i⟫ ^ 2) = d i
  rw [sum_inner_axis,unit_axis,mul_one]

theorem balanced (b u : OB) (hd : ∑ i, d i = 0) : Balanced (diagonals (bil b d) u) :=
  fun g => (trace_diagonals b u d g).trans hd

def joint2 (X : Ax → Aut → ℝ) (i j : Ax) := av fun g => X i g * X j g

theorem joint2_diag (X : Ax → Aut → ℝ) (i : Ax) :
    joint2 X i i = av (fun g => X i g ^ 2) := by
  apply av_congr; intro g; ring

theorem joint2_last (hx : Balanced X) (i : Ax) :
    ∑ j, joint2 X i j = 0 := by
  unfold Balanced at hx
  unfold joint2
  rw [← av_sum univ (fun g j => X i g * X j g)]
  simp only [← mul_sum,hx,mul_zero,av_const]

theorem joint2_perm (h : Sym H) (u : OB) (e : Equiv.Perm Ax) (i j : Ax) :
    joint2 (diagonals H u) (e i) (e j) = joint2 (diagonals H u) i j := by
  have he := av_prod2 h (u.equiv u e) (u i) (u i) (u j) (u j)
  simp only [OrthonormalBasis.equiv_apply_basis] at he
  exact he

def joint3 (X : Ax → Aut → ℝ) (i j l : Ax) := av fun g => X i g * X j g * X l g

theorem joint3_diag (X : Ax → Aut → ℝ) (i : Ax) :
    joint3 X i i i = av (fun g => X i g ^ 3) := by
  apply av_congr; intro g; ring

theorem joint3_last (hx : Balanced X) (i j : Ax) :
    ∑ l, joint3 X i j l = 0 := by
  unfold Balanced at hx
  unfold joint3
  rw [← av_sum univ (fun g l => X i g * X j g * X l g)]
  simp only [← mul_sum,hx,mul_zero,av_const]

theorem joint3_perm (h : Sym H) (u : OB) (e : Equiv.Perm Ax) (i j l : Ax) :
    joint3 (diagonals H u) (e i) (e j) (e l) = joint3 (diagonals H u) i j l := by
  have he := av_prod3 h (u.equiv u e) (u i) (u i) (u j) (u j) (u l) (u l)
  simp only [OrthonormalBasis.equiv_apply_basis] at he
  exact he

def joint4 (X : Ax → Aut → ℝ) (i j l t : Ax) := av fun g => X i g * X j g * X l g * X t g

theorem joint4_diag (X : Ax → Aut → ℝ) (i : Ax) :
    joint4 X i i i i = av (fun g => X i g ^ 4) := by
  apply av_congr; intro g; ring

theorem joint4_last (hx : Balanced X) (i j l : Ax) :
    ∑ t, joint4 X i j l t = 0 := by
  unfold Balanced at hx
  unfold joint4
  rw [← av_sum univ (fun g t => X i g * X j g * X l g * X t g)]
  simp only [← mul_sum,hx,mul_zero,av_const]

theorem joint4_perm (h : Sym H) (u : OB) (e : Equiv.Perm Ax) (i j l t : Ax) :
    joint4 (diagonals H u) (e i) (e j) (e l) (e t) = joint4 (diagonals H u) i j l t := by
  have he := av_prod4 h (u.equiv u e) (u i) (u i) (u j) (u j) (u l) (u l) (u t) (u t)
  simp only [OrthonormalBasis.equiv_apply_basis] at he
  exact he

theorem joint4_diff (X : Ax → Aut → ℝ) (i j : Ax) :
    difference (joint4 X) i j = av (fun g => (X i g - X j g) ^4) := by
  simp only [difference,joint4,← av_mul,← av_add,← av_sub]
  apply av_congr; intro g; ring

end
end Leech24.Symmetry
