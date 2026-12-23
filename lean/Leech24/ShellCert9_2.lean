import Leech24.CountKernel

/-!
# Arithmetic for 9-cycles on words 2048 through 3071
-/
namespace Leech24.Counting.Fast.N9

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_2048_64 :
    Valid 9 2048 64 (encode 9 0 0 2 4 7 11 33 65) := by decide +kernel

theorem check_2112_64 :
    Valid 9 2112 64 (encode 9 0 1 0 1 6 18 30 62) := by decide +kernel

theorem check_2176_64 :
    Valid 9 2176 64 (encode 9 0 0 0 0 2 3 10 22) := by decide +kernel

theorem check_2240_64 :
    Valid 9 2240 64 (encode 9 0 0 1 1 4 5 12 46) := by decide +kernel

theorem check_2304_64 :
    Valid 9 2304 64 (encode 9 0 0 1 3 16 28 69 103) := by decide +kernel

theorem check_2368_64 :
    Valid 9 2368 64 (encode 9 1 1 3 5 20 32 60 146) := by decide +kernel

theorem check_2432_64 :
    Valid 9 2432 64 (encode 9 0 1 2 4 1 14 32 54) := by decide +kernel

theorem check_2496_64 :
    Valid 9 2496 64 (encode 9 0 0 1 1 2 10 36 57) := by decide +kernel

theorem check_2560_64 :
    Valid 9 2560 64 (encode 9 2 1 4 9 13 25 81 129) := by decide +kernel

theorem check_2624_64 :
    Valid 9 2624 64 (encode 9 0 0 1 9 14 41 87 161) := by decide +kernel

theorem check_2688_64 :
    Valid 9 2688 64 (encode 9 0 1 0 1 4 24 41 74) := by decide +kernel

theorem check_2752_64 :
    Valid 9 2752 64 (encode 9 0 0 1 4 9 16 38 82) := by decide +kernel

theorem check_2816_64 :
    Valid 9 2816 64 (encode 9 2 3 6 12 25 49 101 210) := by decide +kernel

theorem check_2880_64 :
    Valid 9 2880 64 (encode 9 3 3 3 7 40 67 133 244) := by decide +kernel

theorem check_2944_64 :
    Valid 9 2944 64 (encode 9 1 0 2 4 12 21 60 122) := by decide +kernel

theorem check_3008_64 :
    Valid 9 3008 64 (encode 9 1 0 2 4 18 39 77 147) := by decide +kernel

end Leech24.Counting.Fast.N9
