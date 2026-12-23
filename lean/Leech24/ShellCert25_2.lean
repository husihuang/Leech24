import Leech24.CountKernel

/-!
# Arithmetic for 25-cycles on words 2048 through 3071
-/
namespace Leech24.Counting.Fast.N25

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_2048_64 :
    Valid 25 2048 64 (encode 25 0 0 0 1 0 0 0 0) := by decide +kernel

theorem check_2112_64 :
    Valid 25 2112 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2176_64 :
    Valid 25 2176 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2240_64 :
    Valid 25 2240 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2304_64 :
    Valid 25 2304 64 (encode 25 0 0 0 0 0 0 1 0) := by decide +kernel

theorem check_2368_64 :
    Valid 25 2368 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2432_64 :
    Valid 25 2432 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2496_64 :
    Valid 25 2496 64 (encode 25 1 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2560_64 :
    Valid 25 2560 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_2624_64 :
    Valid 25 2624 64 (encode 25 0 0 0 0 0 1 0 0) := by decide +kernel

theorem check_2688_64 :
    Valid 25 2688 64 (encode 25 0 0 0 0 1 0 0 1) := by decide +kernel

theorem check_2752_64 :
    Valid 25 2752 64 (encode 25 0 0 0 0 0 0 1 0) := by decide +kernel

theorem check_2816_64 :
    Valid 25 2816 64 (encode 25 0 0 0 0 0 0 0 3) := by decide +kernel

theorem check_2880_64 :
    Valid 25 2880 64 (encode 25 0 0 0 0 2 0 1 2) := by decide +kernel

theorem check_2944_64 :
    Valid 25 2944 64 (encode 25 0 0 0 0 0 0 2 0) := by decide +kernel

theorem check_3008_64 :
    Valid 25 3008 64 (encode 25 0 0 0 0 0 0 0 1) := by decide +kernel

end Leech24.Counting.Fast.N25
