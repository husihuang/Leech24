import Leech24.Gegenbauer
import Leech24.CodeFourier

/-!
# The squared quintic has strictly positive even Gegenbauer coefficients
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}
open Zonal

theorem raw0 (t : ℝ) : raw t 0 = 1 := by
  rw [raw]

theorem raw1 (t : ℝ) : raw t 1 = 22*t := by
  rw [raw]

theorem raw2 (t : ℝ) : raw t 2 = -22 + 528*t^2 := by
  rw [raw,raw1,raw0]
  push_cast; ring

theorem raw3 (t : ℝ) : raw t 3 = -1584*t + 13728*t^3 := by
  rw [raw,raw2,raw1]
  push_cast; ring

theorem raw4 (t : ℝ) : raw t 4 = 1584 - 82368*t^2 + 384384*t^4 := by
  rw [raw,raw3,raw2]
  push_cast; ring

theorem raw5 (t : ℝ) : raw t 5 = 205920*t - 3843840*t^3 + 11531520*t^5 := by
  rw [raw,raw4,raw3]
  push_cast; ring

theorem raw6 (t : ℝ) : raw t 6 = -205920 + 17297280*t^2 - 172972800*t^4 + 369008640*t^6 := by
  rw [raw,raw5,raw4]
  push_cast; ring

theorem raw7 (t : ℝ) : raw t 7 = -40360320*t + 1210809600*t^3 - 7749181440*t^5 + 12546293760*t^7 := by
  rw [raw,raw6,raw5]
  push_cast; ring

theorem raw8 (t : ℝ) : raw t 8 = 40360320 - 4843238400*t^2 + 77491814400*t^4 - 351296225280*t^6 + 451666575360*t^8 := by
  rw [raw,raw7,raw6]
  push_cast; ring

theorem raw9 (t : ℝ) : raw t 9 = 10897286400*t - 464950886400*t^3 + 4742499041280*t^5 - 16259996712960*t^7 + 17163329863680*t^9 := by
  rw [raw,raw8,raw7]
  push_cast; ring

theorem raw10 (t : ℝ) : raw t 10 = -10897286400 + 1743565824000*t^2 - 39520825344000*t^4 + 284549942476800*t^6 - 772349843865600*t^8 + 686533194547200*t^10 := by
  rw [raw,raw9,raw8]
  push_cast; ring

def sharp (t : ℝ) := 2981888/15 * t^2 * (t^2 - 1/16)^2 * (t^2 - 1/4)^2

theorem expansion (t : ℝ) :
    sharp t = 1 + 1495/17*kernel 2 t + 55775/34*kernel 4 t +
      1352377/114*kernel 6 t + 1942304/51*kernel 8 t + 15052856/323*kernel 10 t := by
  norm_num [sharp,kernel,raw2,raw4,raw6,raw8,raw10]
  ring

theorem sharp_one : sharp 1 = 98280 := by norm_num [sharp]

theorem sharp_neg : sharp (-1) = 98280 := by norm_num [sharp]

theorem sharp_at (n : ℤ) (h : -2 ≤ n ∧ n ≤ 2) : sharp ((n:ℝ)/4) = 0 := by
  obtain ⟨ha,hb⟩ := h
  interval_cases n <;> norm_num [sharp]

end Shell

end
end Leech24.Frame
