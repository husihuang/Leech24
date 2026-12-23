import Leech24.CostForm
import Leech24.AffineWave

/-!
# Uniform exponentials along radial segments
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

open Cert Enclose Intermediate

def rate : ℚ := 3141592653589793/1000000000000000
theorem cast_rate : (rate:ℝ) = p₀ := by norm_num [rate,p₀]

def waveJet (B : Band) (f : Wave) := f.jet B.l (B.r-B.l)
def waveValid (B : Band) (f : Wave) := f.valid B.l (B.r-B.l)

theorem wave_ok {f : Wave} (hc : B.waveValid f = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (B.waveJet f).value false t ≤ f.eval (B.x t) ∧ f.eval (B.x t) ≤ (B.waveJet f).value true t := by
  have he := Wave.enclosure (f := f) (l := B.l) (h := B.r-B.l) hc ht
  rw [Rat.cast_sub,← x_line] at he
  exact he

def width (j : Jet) : ℚ := (2*j.err:ℚ)/Enclose.scale

theorem lower_width (j : Jet) (t : ℝ) :
    j.value true t = j.value false t + width j := by
  simp [Jet.value,Jet.signed,width]
  ring

theorem mul_minorant {b x y e : ℝ} (hb : b ≤ 1) (hl : y ≤ x) (hu : x ≤ y+e) :
    b*x ≤ b*y + e := by
  linarith only [hu,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hl)]

def growth (B : Band) := B.waveJet (Wave.real rate)

theorem growth_upper (hc : B.waveValid (Wave.real rate) = true)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hn : B.num p t ≤ 1) :
    B.num p t * Real.exp (p₀*B.x t) ≤
    B.num p t * B.growth.value false t + width B.growth := by
  have he := wave_ok hc ht
  rw [Wave.real_eval,cast_rate,lower_width] at he
  exact mul_minorant hn he.1 he.2

end Band

end
end Leech24.Radial
