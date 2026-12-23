import Leech24.Sextet

/-!
# The sextet reflection is an orthogonal involution
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

def turn (x : Space) : Space :=
  WithLp.toLp 2 (fun i => ∑ j, (coef i j:ℝ)/2*x j)

theorem turn_apply (x : Space) (i : Ax) :
    turn x i = ∑ j, (coef i j:ℝ)/2*x j := rfl

theorem turn_self (x y : Space) : ⟪turn x,y⟫ = ⟪x,turn y⟫ := by
  rw [coords_inner,coords_inner]
  simp only [turn_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [coef_symm]; ring

theorem turn_twice (x : Space) : turn (turn x) = x := by
  ext i
  simp only [turn_apply,mul_sum]
  rw [sum_comm]
  have hd (j) :
      ∑ k, (coef i k:ℝ)/2*((coef k j:ℝ)/2*x j) = if i=j then x j else 0 := by
    calc
      _ = ((∑ k, coef i k * coef k j : ℤ):ℝ)/4 * x j := by
        rw [Int.cast_sum,sum_div,sum_mul]
        apply sum_congr rfl
        intro k _
        rw [Int.cast_mul]; ring
      _ = _ := by rw [coef_dot]; split <;> norm_num
  simp [hd]

def U : Rot where
  toFun := turn
  invFun := turn
  left_inv := turn_twice
  right_inv := turn_twice
  map_add' x y := by ext i; simp [turn_apply,mul_add,sum_add_distrib]
  map_smul' a x := by
    ext i
    simp only [turn_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  norm_map' x := by
    have he := turn_self x (turn x)
    rw [turn_twice,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    change ‖turn x‖ = ‖x‖
    nlinarith [norm_nonneg x,norm_nonneg (turn x)]

theorem U_basis (i : Ax) : U (basisVec i) =
    ∑ j, ((coef (seat (tetrad i) j) i:ℝ)/2) • basisVec (seat (tetrad i) j) := by
  change turn _ = _
  conv_lhs => rw [← basis_sum (turn (basisVec i)),seat_sum]
  rw [sum_eq_single (tetrad i)]
  · simp [turn_apply,basis_at,mul_ite]
  · intro b _ hb
    apply sum_eq_zero
    intro s _
    simp [turn_apply,basis_at,mul_ite,coef,hb]
  simp

end
end Leech24.Symmetry
