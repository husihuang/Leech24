import Leech24.PhaseSeries

/-!
# Disks for the 132 distinct scalar series
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Enclose

def keys : List (ℕ × ℤ) :=
  [(7,-6),(7,-5),(7,-4),(7,-3),(7,-2),(7,-1),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(8,-6),(8,-3),(8,0),(8,3),(9,-6),(9,-4),(9,0),(9,4),(9,6),(9,12)]

def entry (x y : ℤ) : Ball := ⟨⟨x*10^49,y*10^49⟩,10^50⟩

def value00 (l : ℕ) (n : ℤ) : Ball :=
  if l = 7 ∧ n = -6 then entry 36132893022 93447648365 else
  if l = 7 ∧ n = -5 then entry 38742778141 85020777855 else
  if l = 7 ∧ n = -4 then entry 47117038730 63002971739 else
  if l = 7 ∧ n = -3 then entry 61561096407 35235392791 else
  if l = 7 ∧ n = -2 then entry 79572052533 10027569283 else
  if l = 7 ∧ n = -1 then entry 95080509395 (-6870209564) else
  if l = 7 ∧ n = 0 then entry 101257692340 (-12736808245) else
  if l = 7 ∧ n = 1 then entry 95080509395 (-6870209564) else
  if l = 7 ∧ n = 2 then entry 79572052533 10027569283 else
  if l = 7 ∧ n = 3 then entry 61561096407 35235392791 else
  if l = 7 ∧ n = 4 then entry 47117038730 63002971739 else
  if l = 7 ∧ n = 5 then entry 38742778141 85020777855 else
  if l = 8 ∧ n = -6 then entry 17956838289 89402259537 else
  if l = 8 ∧ n = -3 then entry 59809040675 29062218847 else
  if l = 8 ∧ n = 0 then entry 106110673461 (-6111370929) else
  if l = 8 ∧ n = 3 then entry 59809040675 29062218847 else
  if l = 9 ∧ n = -6 then entry 2044015928 82704487418 else
  if l = 9 ∧ n = -4 then entry 32990029265 50599298880 else
  if l = 9 ∧ n = 0 then entry 105807915864 (-572072076) else
  if l = 9 ∧ n = 4 then entry 32990029265 50599298880 else
  if l = 9 ∧ n = 6 then entry 2044015928 82704487418 else
  if l = 9 ∧ n = 12 then entry 105807915864 (-572072076) else
  Ball.zero

def value01 (l : ℕ) (n : ℤ) : Ball :=
  if l = 7 ∧ n = -6 then entry 0 0 else
  if l = 7 ∧ n = -5 then entry 44712007157 6888608086 else
  if l = 7 ∧ n = -4 then entry 79757513689 12134252105 else
  if l = 7 ∧ n = -3 then entry 99287304180 14681297472 else
  if l = 7 ∧ n = -2 then entry 104055117106 14650512158 else
  if l = 7 ∧ n = -1 then entry 101030884069 13417574649 else
  if l = 7 ∧ n = 0 then entry 98748507180 12739376171 else
  if l = 7 ∧ n = 1 then entry 101030884069 13417574649 else
  if l = 7 ∧ n = 2 then entry 104055117106 14650512158 else
  if l = 7 ∧ n = 3 then entry 99287304180 14681297472 else
  if l = 7 ∧ n = 4 then entry 79757513689 12134252105 else
  if l = 7 ∧ n = 5 then entry 44712007157 6888608086 else
  if l = 8 ∧ n = -6 then entry 0 0 else
  if l = 8 ∧ n = -3 then entry 94923317950 26291962657 else
  if l = 8 ∧ n = 0 then entry 93887931602 6111370929 else
  if l = 8 ∧ n = 3 then entry 94923317950 26291962657 else
  if l = 9 ∧ n = -6 then entry 0 0 else
  if l = 9 ∧ n = -4 then entry 71401166426 35062373467 else
  if l = 9 ∧ n = 0 then entry 94192352041 571961106 else
  if l = 9 ∧ n = 4 then entry 71401166426 35062373467 else
  if l = 9 ∧ n = 6 then entry 0 0 else
  if l = 9 ∧ n = 12 then entry (-94192352041) (-571961106) else
  Ball.zero

def value10 (l : ℕ) (n : ℤ) : Ball :=
  if l = 7 ∧ n = -6 then entry (-36132893022) (-93447648365) else
  if l = 7 ∧ n = -5 then entry (-91866888608) (-17029688862) else
  if l = 7 ∧ n = -4 then entry (-53864027119) 57341576270 else
  if l = 7 ∧ n = -3 then entry 18615083547 68445453907 else
  if l = 7 ∧ n = -2 then entry 71343639903 36638077672 else
  if l = 7 ∧ n = -1 then entry 95317477569 1442746074 else
  if l = 7 ∧ n = 0 then entry 101257692340 (-12736808245) else
  if l = 7 ∧ n = 1 then entry 95317477569 1442746074 else
  if l = 7 ∧ n = 2 then entry 71343639903 36638077672 else
  if l = 7 ∧ n = 3 then entry 18615083547 68445453907 else
  if l = 7 ∧ n = 4 then entry (-53864027119) 57341576270 else
  if l = 7 ∧ n = 5 then entry (-91866888608) (-17029688862) else
  if l = 8 ∧ n = -6 then entry (-17956838289) (-89402259537) else
  if l = 8 ∧ n = -3 then entry 21741286215 62841470261 else
  if l = 8 ∧ n = 0 then entry 106110673461 (-6111370929) else
  if l = 8 ∧ n = 3 then entry 21741286215 62841470261 else
  if l = 9 ∧ n = -6 then entry (-2044015928) (-82704487418) else
  if l = 9 ∧ n = -4 then entry (-44101923371) 41275312634 else
  if l = 9 ∧ n = 0 then entry 105807915864 (-572072076) else
  if l = 9 ∧ n = 4 then entry (-44101923371) 41275312634 else
  if l = 9 ∧ n = 6 then entry (-2044015928) (-82704487418) else
  if l = 9 ∧ n = 12 then entry 105807915864 (-572072076) else
  Ball.zero

def value11 (l : ℕ) (n : ℤ) : Ball :=
  if l = 7 ∧ n = -6 then entry 0 0 else
  if l = 7 ∧ n = -5 then entry (-31288571123) 32674788789 else
  if l = 7 ∧ n = -4 then entry 1899841357 80652908608 else
  if l = 7 ∧ n = -3 then entry 59825481072 80587971070 else
  if l = 7 ∧ n = -2 then entry 92769055432 49355924232 else
  if l = 7 ∧ n = -1 then entry 99477012368 22171938468 else
  if l = 7 ∧ n = 0 then entry 98748507180 12739376171 else
  if l = 7 ∧ n = 1 then entry 99477012368 22171938468 else
  if l = 7 ∧ n = 2 then entry 92769055432 49355924232 else
  if l = 7 ∧ n = 3 then entry 59825481072 80587971070 else
  if l = 7 ∧ n = 4 then entry 1899841357 80652908608 else
  if l = 7 ∧ n = 5 then entry (-31288571123) 32674788789 else
  if l = 8 ∧ n = -6 then entry 0 0 else
  if l = 8 ∧ n = -3 then entry 48529696730 85712146900 else
  if l = 8 ∧ n = 0 then entry 93887931602 6111370929 else
  if l = 8 ∧ n = 3 then entry 48529696730 85712146900 else
  if l = 9 ∧ n = -6 then entry 0 0 else
  if l = 9 ∧ n = -4 then entry (-22131014796) 76404939528 else
  if l = 9 ∧ n = 0 then entry 94192352041 571961106 else
  if l = 9 ∧ n = 4 then entry (-22131014796) 76404939528 else
  if l = 9 ∧ n = 6 then entry 0 0 else
  if l = 9 ∧ n = 12 then entry (-94192352041) (-571961106) else
  Ball.zero

def value20 (l : ℕ) (n : ℤ) : Ball :=
  if l = 7 ∧ n = -6 then entry 36132893022 93447648365 else
  if l = 7 ∧ n = -5 then entry (-53138658802) 62728312910 else
  if l = 7 ∧ n = -4 then entry (-43576998591) (-28073898192) else
  if l = 7 ∧ n = -3 then entry 35235392791 (-61561096407) else
  if l = 7 ∧ n = -2 then entry 90715896008 (-39489087670) else
  if l = 7 ∧ n = -1 then entry 102687962300 (-17857986896) else
  if l = 7 ∧ n = 0 then entry 101257692340 (-12736808245) else
  if l = 7 ∧ n = 1 then entry 102687962300 (-17857986896) else
  if l = 7 ∧ n = 2 then entry 90715896008 (-39489087670) else
  if l = 7 ∧ n = 3 then entry 35235392791 (-61561096407) else
  if l = 7 ∧ n = 4 then entry (-43576998591) (-28073898192) else
  if l = 7 ∧ n = 5 then entry (-53138658802) 62728312910 else
  if l = 8 ∧ n = -6 then entry 17956838289 89402259537 else
  if l = 8 ∧ n = -3 then entry 29062218847 (-59809040675) else
  if l = 8 ∧ n = 0 then entry 106110673461 (-6111370929) else
  if l = 8 ∧ n = 3 then entry 29062218847 (-59809040675) else
  if l = 9 ∧ n = -6 then entry 2044015928 82704487418 else
  if l = 9 ∧ n = -4 then entry (-43807112634) (-39699796212) else
  if l = 9 ∧ n = 0 then entry 105807915864 (-572072076) else
  if l = 9 ∧ n = 4 then entry (-43807112634) (-39699796212) else
  if l = 9 ∧ n = 6 then entry 2044015928 82704487418 else
  if l = 9 ∧ n = 12 then entry 105807915864 (-572072076) else
  Ball.zero

def value21 (l : ℕ) (n : ℤ) : Ball :=
  if l = 7 ∧ n = -6 then entry 0 0 else
  if l = 7 ∧ n = -5 then entry (-61992880860) (-16014880705) else
  if l = 7 ∧ n = -4 then entry (-49963963052) (-85759107575) else
  if l = 7 ∧ n = -3 then entry 14681297472 (-99287304180) else
  if l = 7 ∧ n = -2 then entry 65838601039 (-59662529243) else
  if l = 7 ∧ n = -1 then entry 91570819121 (-9740216543) else
  if l = 7 ∧ n = 0 then entry 98748507180 12739376171 else
  if l = 7 ∧ n = 1 then entry 91570819121 (-9740216543) else
  if l = 7 ∧ n = 2 then entry 65838601039 (-59662529243) else
  if l = 7 ∧ n = 3 then entry 14681297472 (-99287304180) else
  if l = 7 ∧ n = 4 then entry (-49963963052) (-85759107575) else
  if l = 7 ∧ n = 5 then entry (-61992880860) (-16014880705) else
  if l = 8 ∧ n = -6 then entry 0 0 else
  if l = 8 ∧ n = -3 then entry 26291962657 (-94923317950) else
  if l = 8 ∧ n = 0 then entry 93887931602 6111370929 else
  if l = 8 ∧ n = 3 then entry 26291962657 (-94923317950) else
  if l = 9 ∧ n = -6 then entry 0 0 else
  if l = 9 ∧ n = -4 then entry (-24977305828) (-76513227850) else
  if l = 9 ∧ n = 0 then entry 94192352041 571961106 else
  if l = 9 ∧ n = 4 then entry (-24977305828) (-76513227850) else
  if l = 9 ∧ n = 6 then entry 0 0 else
  if l = 9 ∧ n = 12 then entry (-94192352041) (-571961106) else
  Ball.zero

def record (t : Test) (j l : ℕ) (n : ℤ) : Ball :=
  if t = 0 then (if j = 0 then value00 l n else value01 l n)
  else if t = 1 then (if j = 0 then value10 l n else value11 l n)
  else (if j = 0 then value20 l n else value21 l n)

def verifyEntry (t : Test) (j : ℕ) (k : ℕ × ℤ) :=
  validSeries t j k.1 k.2 &&
    contains (record t j k.1 k.2) (oneBall t j k.1 k.2)

theorem verifyEntry_ok {t : Test} {j l : ℕ} {n : ℤ}
    (hc : verifyEntry t j (l,n) = true) :
    HasSum (scalar t j l n) (oneSum t j l n) ∧
    (record t j l n).Has (oneSum t j l n) := by
  obtain ⟨hv,hh⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_,contains_ok hh (oneBall_ok hv)⟩
  simp only [validSeries,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact (cutoff t j hv.1.1.1 hv.1.1.2).1

end
end Leech24.PhaseTest
