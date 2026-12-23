import Leech24.ShellOrbit

/-!
# Polarization of the off-diagonal fourth moment in a perpendicular space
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

theorem cross_add (H : Bil) (x y z : Space) (g : Aut) :
    cross H x (y+z) g = cross H x y g + cross H x z g := by simp [cross]

theorem cross_sub (H : Bil) (x y z : Space) (g : Aut) :
    cross H x (y-z) g = cross H x y g - cross H x z g := by simp [cross]

theorem cross_scale (H : Bil) (x y : Space) (a : ℝ) (g : Aut) :
    cross H x (a • y) g = a * cross H x y g := by simp [cross]

def fourthX (H : Bil) (x y : Space) := av (fun g => cross H x y g ^ 4)

theorem perp_power (h : Sym H) (hy : q y = 1)
    (hxy : ⟪x,y⟫ = 0) (hxz : ⟪x,z⟫ = 0) :
    fourthX H x z = q z^2 * fourthX H x y := by
  let e := mirror (‖z‖ • y) z
  have ha : e x = x := mirror_fixed (by rw [real_inner_smul_right,hxy,hxz,mul_zero])
  have hb : e (‖z‖ • y) = z := mirror_move (by rw [q_smul,hy,mul_one]; rfl)
  have hh := av_power h (by decide : 4 ≤ 4) x (‖z‖ • y) e
  simp only [ha,hb,cross_scale,mul_pow,av_mul] at hh
  rw [fourthX,hh,fourthX,q,← pow_mul]

theorem pair_fourth (A B : Aut → ℝ) :
    av (fun g => (A g + B g)^4) + av (fun g => (A g - B g)^4) =
      2 * av (fun g => A g^4) + 2 * av (fun g => B g^4) +
      12 * av (fun g => A g^2 * B g^2) := by
  simp only [← av_mul,← av_add]
  apply av_congr; intro g; ring

theorem perp_pair (h : Sym H) (hy : q y = 1) (hz : q z = 1)
    (hxy : ⟪x,y⟫ = 0) (hxz : ⟪x,z⟫ = 0) (hyz : ⟪y,z⟫ = 0) :
    3*av (fun g => cross H x y g ^2 * cross H x z g ^2) = fourthX H x y := by
  have hh := pair_fourth (cross H x y) (cross H x z)
  simp only [← cross_add,← cross_sub] at hh
  change fourthX H x (y+z) + fourthX H x (y-z) = 2*fourthX H x y + 2*fourthX H x z +
    12*av (fun g => cross H x y g ^2 * cross H x z g ^2) at hh
  rw [perp_power h hy hxy (by rw [inner_add_right,hxy,hxz,add_zero] : ⟪x,y+z⟫ = 0),
    perp_power h hy hxy (by rw [inner_sub_right,hxy,hxz,sub_zero] : ⟪x,y-z⟫ = 0),
    perp_power h hy hxy hxz,q_add,q_sub,hy,hz,hyz] at hh
  linarith only [hh]

end
end Leech24.Symmetry
