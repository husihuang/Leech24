import Leech24.LineMoment
import Leech24.StretchCap

/-!
# Recovering the complete aligned quadratic form
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Rigidity

theorem E_cross (i j : Ax) (v : Space) :
    E (fun x => x i*v i*(x j*v j)) =
      if j = i then diagonal i*(v i)^2 else 0 := by
  have he (x : Space) : x i*v i*(x j*v j) = (v i*v j)*(x i*x j) := by ring
  simp only [he,E_mul]
  by_cases hh : j = i
  · subst j
    rw [if_pos rfl,diagonal,← sq,← show
      E (fun x => x i*x i) = E (fun x => x i ^ 2) by simp [sq],mul_comm]
  rw [if_neg hh,off_zero (Ne.symm hh),mul_zero]

theorem E_inner (v : Space) :
    E (fun x => ⟪x,v⟫^2) = mass*rest*q v + mass*c₀*(v 0)^2 := by
  have he (x : Space) : ⟪x,v⟫^2 = ∑ i, ∑ j, x i*v i*(x j*v j) := by
    rw [coords_inner,sq,sum_mul]
    simp only [mul_sum]
  simp only [he,E_sum,E_cross,sum_ite_eq',mem_univ,if_true]
  simp only [diagonal_eq,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,if_true,← mul_sum,← q_coord]

theorem aligned_quad (b : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0)
    (u : Aut) :
    E (fun x => quad b d (u.val.symm x)) = mass * (c₀ * quad b d (u.val.symm (basisVec 0))) := by
  have he (x y : Space) : ⟪u.val.symm x,y⟫ = ⟪x,u.val y⟫ := by
    rw [← u.val.inner_map_map (u.val.symm x) y,LinearIsometryEquiv.apply_symm_apply]
  have h0 (y : Space) : ⟪basisVec 0,y⟫ = y 0 := by rw [real_inner_comm,coord_right]
  simp only [quad,he,E_sum,E_mul,E_inner,iso_q,h0]
  have hq (i) : q (b i) = 1 := by simp [q,b.norm_eq_one]
  simp only [hq,mul_one,mul_add,sum_add_distrib]
  rw [← sum_mul,hd,zero_mul,zero_add,← mul_assoc,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem choose_line (b : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0)
    (hv : sqrt 8 • v ∈ Standard.Λ) (hq : q v = 1) :
    ∃ g : Aut, c₀*quad b d v ≤ sample (quad b d) g := by
  have hp : q (sqrt 8 • v) = 8 := by rw [q_smul,Real.sq_sqrt (by norm_num),hq,mul_one]
  obtain ⟨u,hu⟩ := eight_axis hv hp
  have h0 : u.val.symm (basisVec 0) = v := by
    rw [map_smul,← show sqrt 8 = sqrt 2 * 2 by
      rw [show (8:ℝ) = 2*2^2 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]] at hu
    rw [← smul_right_injective Space (by positivity : sqrt 8 ≠ 0) hu,
      LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨g,hg⟩ := success _ _ (aligned_quad b hd u).ge
  rw [h0] at hg
  exact ⟨u⁻¹*g,hg⟩

end
end Leech24.Simplex
