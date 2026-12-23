import Leech24.SlotFilling

/-!
# A change of orthonormal coordinates in two slots
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Function
variable [DecidableEq I] {s : Finset I}

theorem inner_basisVec (x : Space) (i : Ax) : ⟪x,basisVec i⟫ = x i := by
  simp [coords_inner,basis_at,mul_ite]

theorem basis_kronecker (i j : Ax) : ⟪basisVec i,basisVec j⟫ = if i = j then 1 else 0 := by
  simp only [inner_basisVec,basis_at,eq_comm (a:=i)]

theorem orth_rows (g : Rot) (i j : Ax) :
    ∑ k, g (basisVec k) i * g (basisVec k) j = if i=j then 1 else 0 := by
  have he (k i) : g (basisVec k) i = g.symm (basisVec i) k := by
    rw [← inner_basisVec (g (basisVec k)) i,← inner_basisVec (g.symm (basisVec i)) k,← g.symm.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply,real_inner_comm]
  simp_rw [he]
  rw [← coords_inner,g.symm.inner_map_map,basis_kronecker]

omit [Fintype I] in
theorem two_expand (R : Mult I) (v : I → Space) (hab : a ≠ b) (z : Space) :
    R (update (update v a z) b z) =
    ∑ i, ∑ j, z i*z j * R (update (update v a (basisVec i)) b (basisVec j)) := by
  conv_lhs => rw [← basis_sum z]
  rw [update_comm hab,R.map_update_sum]
  apply sum_congr rfl
  intro i _
  rw [R.map_update_smul,update_comm hab.symm,R.map_update_sum,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun j _ => by rw [R.map_update_smul,smul_eq_mul,mul_assoc]

omit [Fintype I] in
theorem two_trace (R : Mult I) (v : I → Space) (hab : a ≠ b) (g : Rot) :
    ∑ k, R (update (update v a (g (basisVec k))) b (g (basisVec k))) =
    ∑ k, R (update (update v a (basisVec k)) b (basisVec k)) := by
  simp_rw [two_expand R v hab (g _)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,orth_rows,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

end
end Leech24.Symmetry
