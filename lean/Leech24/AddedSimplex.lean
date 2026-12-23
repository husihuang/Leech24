import Leech24.SimplexData
import Leech24.IntegralGrid
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Restoring the unit ball by adjoining a centered regular simplex
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

def fac : ℝ := 1.0000125
theorem fac_pos : 0 < fac := by norm_num [fac]
theorem fac_ge : 1 ≤ fac := by norm_num [fac]

abbrev Aux := EuclideanSpace ℝ Node
abbrev Big := WithLp 2 (Space × Aux)

def pt (i : Node) : Aux := WithLp.toLp 2 fun j => if j=i then 1 else 0
def avg : Aux := WithLp.toLp 2 fun _ => 1/25
def reg (i : Node) := pt i - avg

theorem pt_dot (x : Aux) (i : Node) : ⟪pt i,x⟫ = x i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,pt]

theorem pt_norm (i : Node) : q (pt i) = 1 := by
  rw [q,← real_inner_self_eq_norm_sq,pt_dot]
  simp [pt]

theorem avg_norm : q avg = 1/25 := by
  rw [q,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  norm_num [dotProduct,avg,Node]

theorem reg_norm (i : Node) : q (reg i) = 24/25 := by
  rw [reg,q_sub,pt_norm,avg_norm,pt_dot]
  norm_num [avg]

theorem reg_pair (h : i ≠ j) : q (reg i-reg j) = 2 := by
  rw [reg,reg,sub_sub_sub_cancel_right,q_sub,pt_norm,pt_norm,pt_dot]
  norm_num [pt,h]

def lift (w : Node → Space) (i : Node) : Big :=
  WithLp.toLp 2 ((√fac)⁻¹ • w i,√((fac-1)/fac) • reg i)

theorem first (v : Big) : q v = q v.fst + q v.snd := WithLp.prod_norm_sq_eq_of_L2 _

theorem lift_norm (hr : ∀ k, q (w k) ≤ 1.0000005) (i : Node) :
    q (lift w i) ≤ 1 := by
  rw [first]
  simp only [lift,WithLp.toLp_fst,WithLp.toLp_snd,q_smul,inv_pow,sq_sqrt fac_pos.le,
    sq_sqrt (div_nonneg (sub_nonneg.mpr fac_ge) fac_pos.le),reg_norm]
  unfold fac; linarith only [hr i]

theorem lift_length (h : i ≠ j) (w : Node → Space) :
    q (lift w i-lift w j) = q (w i-w j)/fac + ((fac-1)/fac)*2 := by
  rw [first]
  simp only [lift,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,← smul_sub,
    q_smul,inv_pow,sq_sqrt fac_pos.le,sq_sqrt (div_nonneg (sub_nonneg.mpr fac_ge) fac_pos.le),
    reg_pair h]
  rw [div_eq_inv_mul (q _)]

theorem lift_min (hm : ∀ i j, i ≠ j → 2 ≤ q (w i-w j)) :
    ∀ i j, i ≠ j → 2 ≤ q (lift w i-lift w j) := by
  intro i j h
  rw [lift_length h]; norm_num [fac,div_eq_mul_inv]
  linarith only [hm i j h]

end
end Leech24.Lifted
