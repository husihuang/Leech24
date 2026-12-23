import Leech24.PerpMoment

/-!
# The fourth power of a difference of two orthogonal diagonal entries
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

theorem move_two {v w : Space} (hx : q x = q v) (hy : q y = q w)
    (hi : ⟪x,y⟫ = ⟪v,w⟫) :
    ∃ e : Rot, e x = v ∧ e y = w := by
  let f := mirror x v
  have hf : f x = v := mirror_move hx
  have h0 : ⟪v,f y⟫ = ⟪v,w⟫ := by
    rw [← hi,← hf,f.inner_map_map]
  refine ⟨f.trans (mirror (f y) w),?_,?_⟩
  · rw [LinearIsometryEquiv.trans_apply,hf,mirror_fixed h0]
  rw [LinearIsometryEquiv.trans_apply]
  apply mirror_move
  exact (iso_q f y).trans hy

theorem cross_difference (h : Sym H) (x y : Space) (g : Aut) :
    cross H (x+y) (x-y) g = valQ H x g - valQ H y g := by
  simp only [cross,valQ,map_add,map_sub,LinearMap.add_apply]
  rw [h (g.val y) (g.val x)]
  ring

theorem rotated_diff (h : Sym H) (hx : q x = 1) (hy : q y = 1) (hi : ⟪x,y⟫ = 0) :
    av (fun g => (valQ H x g - valQ H y g)^4) = 16 * fourthX H x y := by
  obtain ⟨e,he,hf⟩ := move_two (x := sqrt 2 • x) (y := sqrt 2 • y)
    (v := x+y) (w := x-y)
    (by rw [q_smul,q_add,hi,hx,hy,Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [q_smul,q_sub,hi,hx,hy,Real.sq_sqrt (by norm_num)]; norm_num)
    (by rw [real_inner_smul_left,real_inner_smul_right,hi,inner_add_left,
          inner_sub_right,inner_sub_right,real_inner_comm x y,hi,real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq,← q,← q,hx,hy]; ring)
  have hh := av_power h (by decide : 4 ≤ 4) (sqrt 2 • x) (sqrt 2 • y) e
  rw [he,hf] at hh
  have scale (g) : cross H (sqrt 2 • x) (sqrt 2 • y) g ^ 4 = 16 * cross H x y g ^4 := by
    simp only [cross,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← sq,Real.sq_sqrt (by norm_num),mul_pow]
    norm_num
  simp_rw [cross_difference h,scale,av_mul] at hh
  exact hh

end
end Leech24.Symmetry
