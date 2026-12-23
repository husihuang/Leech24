import Leech24.CountKernel

/-!
# Arithmetic for 9-cycles on words 3072 through 4095
-/
namespace Leech24.Counting.Fast.N9

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_3072_64 :
    Valid 9 3072 64 (encode 9 0 0 0 0 0 3 15 38) := by decide +kernel

theorem check_3136_64 :
    Valid 9 3136 64 (encode 9 0 0 0 2 3 8 20 55) := by decide +kernel

theorem check_3200_64 :
    Valid 9 3200 64 (encode 9 0 0 0 0 1 3 5 17) := by decide +kernel

theorem check_3264_64 :
    Valid 9 3264 64 (encode 9 0 0 0 0 1 1 9 19) := by decide +kernel

theorem check_3328_64 :
    Valid 9 3328 64 (encode 9 0 0 0 1 3 7 26 71) := by decide +kernel

theorem check_3392_64 :
    Valid 9 3392 64 (encode 9 0 0 0 3 7 29 56 99) := by decide +kernel

theorem check_3456_64 :
    Valid 9 3456 64 (encode 9 0 0 0 0 0 2 6 27) := by decide +kernel

theorem check_3520_64 :
    Valid 9 3520 64 (encode 9 0 0 0 0 4 9 33 64) := by decide +kernel

theorem check_3584_64 :
    Valid 9 3584 64 (encode 9 0 0 0 2 7 12 33 58) := by decide +kernel

theorem check_3648_64 :
    Valid 9 3648 64 (encode 9 1 0 2 3 5 18 34 83) := by decide +kernel

theorem check_3712_64 :
    Valid 9 3712 64 (encode 9 0 0 0 1 4 4 12 27) := by decide +kernel

theorem check_3776_64 :
    Valid 9 3776 64 (encode 9 0 0 0 1 3 2 19 40) := by decide +kernel

theorem check_3840_64 :
    Valid 9 3840 64 (encode 9 0 1 1 7 16 29 57 132) := by decide +kernel

theorem check_3904_64 :
    Valid 9 3904 64 (encode 9 1 0 2 9 14 35 85 152) := by decide +kernel

theorem check_3968_64 :
    Valid 9 3968 64 (encode 9 0 0 0 3 6 18 25 58) := by decide +kernel

theorem check_4032_64 :
    Valid 9 4032 64 (encode 9 0 1 1 3 6 15 31 78) := by decide +kernel

end Leech24.Counting.Fast.N9
