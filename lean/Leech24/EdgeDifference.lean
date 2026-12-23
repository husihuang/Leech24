import Leech24.EdgeSquareBound

/-!
# A homogeneous polynomial test for the weighted interval comparison
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

open Enclose Intermediate
def factor : ℚ := 650353/1000000/(600*(3211342/10000))

theorem factor_cast : (factor:ℝ) = rate := by norm_num [factor,rate]

def wave := Wave.real (2*Band.rate)

def approx (B : Band) := (B.waveJet wave).value true

theorem approx_upper (hc : B.waveValid wave = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (2*(p₀*B.x t)) ≤ approx B t := by
  have h := (Band.wave_ok hc ht).2
  rw [wave,Wave.real_eval,Rat.cast_mul,Band.cast_rate,Rat.cast_ofNat,mul_assoc] at h
  exact h

def value (B : Band) (c : ℚ) (M D : ℝ → ℝ) (t : ℝ) :=
  difference (B.x t) (U.atQ (B.x t)) (Z.atQ (B.x t)) ((piece B).atQ (B.x t))
    (M t) (D t) c (approx B t)

def form (B : Band) (c : ℚ) (M D : ℤ → Form → Form) (r : ℤ) (z : Form) :=
  let a := B.lengthForm r z
  let g := (B.waveJet wave).form true r z
  let pos := (((M r z).pow 2).mul ((U.form r a).pow 23)).mul ((Z.form r a).pow 25)
  let neg := ((((Form.rat ((c*factor)^2/2)).mul a).mul ((D r z).pow 2)).mul
    (((piece B).form r a).pow 25)).mul g
  Form.sub r pos neg

variable {M D : ℝ → ℝ} {mf df : ℤ → Form → Form}

theorem realizes (B : Band) (c : ℚ) (hm : Form.Realizes mf M) (hd : Form.Realizes df D) :
    Form.Realizes (form B c mf df) (value B c M D) := by
  intro r z f h
  have ha := B.length_ok h
  have hp := (((hm h).pow 2).mul ((U.correct ha).pow 23)).mul ((Z.correct ha).pow 25)
  have hn := ((((Form.Rep.rat r ((c*factor)^2/2)).mul ha).mul ((hd h).pow 2)).mul
    (((piece B).correct ha).pow 25)).mul ((B.waveJet wave).realizes true h)
  apply (hp.sub hn).congr
  intro t _
  simp only [value,difference,approx,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,factor_cast]
  ring

theorem continuous (B : Band) (c : ℚ) (hm : Continuous M) (hd : Continuous D) :
    Continuous (value B c M D) := by
  have he : Continuous (approx B) := (B.waveJet wave).continuous true
  unfold value difference
  fun_prop

end Edge
end
end Leech24.Radial
