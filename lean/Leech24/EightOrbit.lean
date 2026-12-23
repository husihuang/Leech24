import Leech24.EightMaximum

/-!
# Transitivity of the Leech automorphism group on the shell of squared length eight
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Finset
open Matrix
open scoped Matrix
open Real (sqrt)
variable {i j l m : Ax} {x y : Space} {p : Fin 4 → Ax} {z : ZVec}
  {g : Aut} {s : ℝ}


theorem eight_axis (hx : x ∈ Standard.Λ) (hq : q x = 8) :
    ∃ g : Aut, g.val x = (sqrt 2 * 2) • basisVec 0 := by
  obtain ⟨g,i,hg⟩ := peak_exists (sqrt 8 • x)
  rw [map_smul] at hg
  have he := (iso_q g.val x).trans hq
  obtain ⟨f,hf⟩ := scaled_profile ((act_mem g _).mp hx) he
  have hh : q (sqrt 8 • g.val x) = 64 := by
    rw [q_smul,Real.sq_sqrt (by norm_num),he]; norm_num
  obtain ⟨k,hk⟩ := reach_axis hf hh hg
  refine ⟨k*g,?_⟩
  apply smul_right_injective Space (by positivity : sqrt 8 ≠ 0)
  change sqrt 8 • k.val (g.val x) = sqrt 8 • (sqrt 2 * 2) • basisVec 0
  rw [← map_smul,hk,smul_smul,show sqrt 8*(sqrt 2*2) = 8 by
    rw [← mul_assoc,mul_comm (sqrt 8),sqrt_scale]; norm_num]

theorem eight_transitive (hx : x ∈ Standard.Λ) (hq : q x = 8)
    (hy : y ∈ Standard.Λ) (hr : q y = 8) : ∃ g : Aut, g.val x = y := by
  obtain ⟨g,hg⟩ := eight_axis hx hq
  obtain ⟨k,hk⟩ := eight_axis hy hr
  refine ⟨k⁻¹*g,?_⟩
  change k.val.symm (g.val x) = y
  rw [hg,← hk,LinearIsometryEquiv.symm_apply_apply]

end
end Leech24.Symmetry
