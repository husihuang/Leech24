import Leech24.CountKernel

/-!
# Arithmetic for 7-cycles on words 2048 through 3071
-/
namespace Leech24.Counting.Fast.N7

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_2048_64 :
    Valid 7 2048 64 (encode 7 0 0 2 3 11 31 113 273) := by decide +kernel

theorem check_2112_64 :
    Valid 7 2112 64 (encode 7 0 0 2 8 20 71 178 452) := by decide +kernel

theorem check_2176_64 :
    Valid 7 2176 64 (encode 7 0 1 3 7 20 58 195 455) := by decide +kernel

theorem check_2240_64 :
    Valid 7 2240 64 (encode 7 1 1 4 21 57 145 318 686) := by decide +kernel

theorem check_2304_64 :
    Valid 7 2304 64 (encode 7 0 0 0 1 7 18 62 171) := by decide +kernel

theorem check_2368_64 :
    Valid 7 2368 64 (encode 7 0 1 2 4 17 39 121 286) := by decide +kernel

theorem check_2432_64 :
    Valid 7 2432 64 (encode 7 0 0 3 5 14 42 113 297) := by decide +kernel

theorem check_2496_64 :
    Valid 7 2496 64 (encode 7 0 0 3 12 33 92 214 470) := by decide +kernel

theorem check_2560_64 :
    Valid 7 2560 64 (encode 7 0 0 1 6 22 72 184 435) := by decide +kernel

theorem check_2624_64 :
    Valid 7 2624 64 (encode 7 2 1 5 18 52 117 310 659) := by decide +kernel

theorem check_2688_64 :
    Valid 7 2688 64 (encode 7 2 0 8 15 48 131 300 654) := by decide +kernel

theorem check_2752_64 :
    Valid 7 2752 64 (encode 7 2 5 14 33 96 202 469 966) := by decide +kernel

theorem check_2816_64 :
    Valid 7 2816 64 (encode 7 0 3 4 9 20 57 131 335) := by decide +kernel

theorem check_2880_64 :
    Valid 7 2880 64 (encode 7 0 1 2 18 38 96 215 482) := by decide +kernel

theorem check_2944_64 :
    Valid 7 2944 64 (encode 7 0 0 5 15 37 99 212 492) := by decide +kernel

theorem check_3008_64 :
    Valid 7 3008 64 (encode 7 0 3 6 23 67 161 334 724) := by decide +kernel

end Leech24.Counting.Fast.N7
