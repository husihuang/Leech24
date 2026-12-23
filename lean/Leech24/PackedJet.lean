import Leech24.PackedSeries

/-!
# Clearing denominators in a weighted Taylor approximation
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

open Cert.Code

def bump (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y::ys => (x+y)::ys

theorem bump_ok (x : ℤ) (l : List ℤ) (t : ℝ) :
    series t (bump x l) = series t l + x := by
  cases l <;> simp [bump,series]
  ring

def pack (j : Jet) (c : ℚ) (up : Bool) : Packed :=
  let a := c/(Enclose.scale:ℚ)
  ⟨(bump (Jet.signed up j.err) j.re).map (a.num*·),a.den⟩

theorem pack_pos (j : Jet) (c : ℚ) (up : Bool) : 0 < (pack j c up).d := Rat.den_pos _

theorem pack_value (j : Jet) (c : ℚ) (up : Bool) (t : ℝ) :
    (pack j c up).value t = (c:ℝ)*j.value up t := by
  have h : ∀ (q : ℚ) (y : ℝ), (q.num:ℝ)*y/q.den = q*y := by
    intro q y
    rw [Rat.cast_def]
    ring
  simp only [Packed.value,pack,Packed.scale_list,bump_ok,h,Jet.value,Rat.cast_div,Rat.cast_intCast]
  ring

def Tone.poly (u : Tone) (B : Band) := pack (B.waveJet u.shifted) u.amp false

theorem Tone.poly_val (u : Tone) (B : Band) (t : ℝ) :
    (u.poly B).value t = u.lower B t := pack_value _ _ _ _

end
end Leech24.Radial
