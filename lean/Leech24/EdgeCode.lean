import Leech24.AngleWeight
import Leech24.BandJet

/-!
# The four rational polynomials for the edge inequalities
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

structure Coefs where
  v : List ℤ
  d : ℤ

def Coefs.atQ (c : Coefs) (q : ℝ) := Code.series q c.v / c.d
def Coefs.form (c : Coefs) (r : ℤ) (z : Form) :=
  (Form.eval r z c.v).mul (Form.rat (c.d:ℚ)⁻¹)

theorem Coefs.correct (c : Coefs) : Form.Realizes c.form c.atQ := by
  intro r a f h
  apply ((h.eval c.v).mul (Form.Rep.rat _ (c.d:ℚ)⁻¹)).congr
  intro t _
  simp [atQ,div_eq_mul_inv]

@[fun_prop] theorem Coefs.cont (c : Coefs) : Continuous c.atQ :=
  (Enclose.Jet.series_continuous c.v).div_const _

def Z : Coefs := ⟨[494648,70840,-74662,-5292,3087],500000⟩

def U : Coefs := ⟨[-16444,4125],1000⟩

def VL : Coefs := ⟨[-71014172249495012003125,14096330274009876475000,15322979501442847373000,-5081193704236804423200,-23106779814345536208,145064736827769024000,-11740897101826368000,7647659712000000],2031360000000000000000⟩

def VR : Coefs := ⟨[-240757069014070068857375,60142061805477179561000,45027113684263441639000,-16902321090767445597600,342154057060562591376,417211640803518624000,-38571444765999936000,286787239200000000],6094080000000000000000⟩

theorem z_eval (q : ℝ) : Z.atQ q = Bernstein.scale (q/4-1) := by
  norm_num [Coefs.atQ,Z,Code.series,Bernstein.scale,Bernstein.den,lam,edgeW]
  ring

theorem u_eval (q : ℝ) : U.atQ q = edgeU (q/4-1) := by
  norm_num [Coefs.atQ,U,Code.series,edgeU,m,a,shift]
  ring

set_option maxHeartbeats 1400000

theorem vl_eval (q : ℝ) : VL.atQ q = Bernstein.polyV (q/4-1) 0 := by
  norm_num [Coefs.atQ,VL,Code.series,Bernstein.polyV,Bernstein.scale,Bernstein.den,lam,
    edgeW,p,m,a,b,edgeU,shift,τ,θ,ζ]
  ring

theorem vr_eval (q : ℝ) :
    VR.atQ q = Bernstein.polyV (q/4-1) ((q/4-1-1/12)^2) := by
  norm_num [Coefs.atQ,VR,Code.series,Bernstein.polyV,Bernstein.scale,Bernstein.den,lam,
    edgeW,p,m,a,b,edgeU,shift,τ,θ,ζ]
  ring

end Edge
end
end Leech24.Radial
