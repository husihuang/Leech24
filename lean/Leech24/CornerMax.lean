import Leech24.Equation29

/-!
# An exact rational envelope for the four endpoint values
-/
namespace Leech24.Isotropic
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Auxiliary
open Real (pi)
variable {t : ℝ} {u : Tone} {v r : ℚ} {xs : List Tone} {ys : List (ℚ × ℚ)}

def cornerQ (u : Tone) (p t : ℚ) :=
  (1+t/24)^2 + ((u.f*(1+t/24)-2*p)/u.a)^2 + (1+u.f^2/u.a^2)*(546/1000)/24

def cap (u : Tone) := max (max (cornerQ u Band.rate 0) (cornerQ u Band.rate (735/1000)))
  (max (cornerQ u piBound 0) (cornerQ u piBound (735/1000)))

theorem cast_corner (u : Tone) (p t : ℚ) :
    (cornerQ u p t:ℝ) = corner u.a u.f p t := by simp [cornerQ,corner]

theorem mean_le (u : Tone) (ht : 0 ≤ t) (ht' : t ≤ 735/1000) :
    meanCap u.a u.f t ≤ (cap u:ℝ) := by
  apply mean_ends ht ht'
  intro p hp y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hy
  simp only [cap,Rat.cast_max,cast_corner,Band.cast_rate,cast_piBound,Rat.cast_zero,
    Rat.cast_div,Rat.cast_ofNat]
  rcases hp with rfl|rfl <;> rcases hy with rfl|rfl
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

def budget : ℚ := (116/100)*231818/10^8
def coef (u : Tone) :=
  2*u.w*((u.a^2+u.f^2)/(8*Band.rate^2))^12 * (cap u)^6

def fitsTerm (u : Tone) (r v : ℚ) :=
  decide (0 < u.a) && decide (0 ≤ u.w) && decide (r = (u.a^2+u.f^2)/(8*u.a)) &&
  decide (coef u ≤ budget*v)

def valid : List Tone → List (ℚ × ℚ) → Bool
  | [],[] => true
  | u::us,(r,v)::rs => fitsTerm u r v && valid us rs
  | _,_ => false

end
end Leech24.Isotropic
