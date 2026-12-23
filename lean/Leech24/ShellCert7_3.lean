import Leech24.CountKernel

/-!
# Arithmetic for 7-cycles on words 3072 through 4095
-/
namespace Leech24.Counting.Fast.N7

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_3072_64 :
    Valid 7 3072 64 (encode 7 0 0 1 4 15 55 144 346) := by decide +kernel

theorem check_3136_64 :
    Valid 7 3136 64 (encode 7 1 2 2 16 40 111 279 584) := by decide +kernel

theorem check_3200_64 :
    Valid 7 3200 64 (encode 7 1 1 4 14 40 117 275 577) := by decide +kernel

theorem check_3264_64 :
    Valid 7 3264 64 (encode 7 4 5 12 34 79 215 450 855) := by decide +kernel

theorem check_3328_64 :
    Valid 7 3328 64 (encode 7 0 0 0 2 4 29 77 200) := by decide +kernel

theorem check_3392_64 :
    Valid 7 3392 64 (encode 7 0 0 2 6 17 56 147 367) := by decide +kernel

theorem check_3456_64 :
    Valid 7 3456 64 (encode 7 0 0 2 4 22 52 151 359) := by decide +kernel

theorem check_3520_64 :
    Valid 7 3520 64 (encode 7 1 0 3 18 44 119 270 572) := by decide +kernel

theorem check_3584_64 :
    Valid 7 3584 64 (encode 7 2 0 1 9 32 92 226 502) := by decide +kernel

theorem check_3648_64 :
    Valid 7 3648 64 (encode 7 1 2 10 16 72 160 374 781) := by decide +kernel

theorem check_3712_64 :
    Valid 7 3712 64 (encode 7 0 4 5 28 62 158 377 797) := by decide +kernel

theorem check_3776_64 :
    Valid 7 3776 64 (encode 7 5 5 19 46 127 276 573 1087) := by decide +kernel

theorem check_3840_64 :
    Valid 7 3840 64 (encode 7 0 0 1 3 18 51 129 350) := by decide +kernel

theorem check_3904_64 :
    Valid 7 3904 64 (encode 7 0 2 3 13 34 103 241 542) := by decide +kernel

theorem check_3968_64 :
    Valid 7 3968 64 (encode 7 1 1 3 12 40 98 231 540) := by decide +kernel

theorem check_4032_64 :
    Valid 7 4032 64 (encode 7 1 2 12 33 73 179 389 808) := by decide +kernel

end Leech24.Counting.Fast.N7
