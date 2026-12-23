import Leech24.CountKernel

/-!
# Arithmetic for 25-cycles on words 3072 through 4095
-/
namespace Leech24.Counting.Fast.N25

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_3072_64 :
    Valid 25 3072 64 (encode 25 0 0 0 0 0 0 1 0) := by decide +kernel

theorem check_3136_64 :
    Valid 25 3136 64 (encode 25 0 0 0 0 0 1 0 1) := by decide +kernel

theorem check_3200_64 :
    Valid 25 3200 64 (encode 25 0 0 0 0 0 0 0 3) := by decide +kernel

theorem check_3264_64 :
    Valid 25 3264 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_3328_64 :
    Valid 25 3328 64 (encode 25 0 0 0 0 0 0 0 1) := by decide +kernel

theorem check_3392_64 :
    Valid 25 3392 64 (encode 25 0 0 0 1 0 1 3 2) := by decide +kernel

theorem check_3456_64 :
    Valid 25 3456 64 (encode 25 0 0 0 0 1 1 0 0) := by decide +kernel

theorem check_3520_64 :
    Valid 25 3520 64 (encode 25 0 0 0 0 0 1 0 1) := by decide +kernel

theorem check_3584_64 :
    Valid 25 3584 64 (encode 25 0 0 0 0 0 0 0 1) := by decide +kernel

theorem check_3648_64 :
    Valid 25 3648 64 (encode 25 0 0 0 0 1 0 0 2) := by decide +kernel

theorem check_3712_64 :
    Valid 25 3712 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_3776_64 :
    Valid 25 3776 64 (encode 25 0 0 0 1 0 0 0 0) := by decide +kernel

theorem check_3840_64 :
    Valid 25 3840 64 (encode 25 1 0 0 0 0 0 0 2) := by decide +kernel

theorem check_3904_64 :
    Valid 25 3904 64 (encode 25 0 0 0 0 0 0 3 4) := by decide +kernel

theorem check_3968_64 :
    Valid 25 3968 64 (encode 25 0 0 0 0 0 0 1 1) := by decide +kernel

theorem check_4032_64 :
    Valid 25 4032 64 (encode 25 4 0 0 1 0 0 1 0) := by decide +kernel

end Leech24.Counting.Fast.N25
