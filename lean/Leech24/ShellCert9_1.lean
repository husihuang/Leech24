import Leech24.CountKernel

/-!
# Arithmetic for 9-cycles on words 1024 through 2047
-/
namespace Leech24.Counting.Fast.N9

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_1024_64 :
    Valid 9 1024 64 (encode 9 0 0 0 1 0 7 10 28) := by decide +kernel

theorem check_1088_64 :
    Valid 9 1088 64 (encode 9 0 0 3 3 5 14 35 68) := by decide +kernel

theorem check_1152_64 :
    Valid 9 1152 64 (encode 9 0 0 0 0 1 1 4 14) := by decide +kernel

theorem check_1216_64 :
    Valid 9 1216 64 (encode 9 0 0 0 1 4 5 12 46) := by decide +kernel

theorem check_1280_64 :
    Valid 9 1280 64 (encode 9 1 1 2 3 11 14 30 76) := by decide +kernel

theorem check_1344_64 :
    Valid 9 1344 64 (encode 9 1 2 3 6 11 34 69 148) := by decide +kernel

theorem check_1408_64 :
    Valid 9 1408 64 (encode 9 0 0 0 1 2 4 17 36) := by decide +kernel

theorem check_1472_64 :
    Valid 9 1472 64 (encode 9 2 0 1 1 6 21 35 87) := by decide +kernel

theorem check_1536_64 :
    Valid 9 1536 64 (encode 9 0 0 1 1 5 19 37 84) := by decide +kernel

theorem check_1600_64 :
    Valid 9 1600 64 (encode 9 0 0 1 5 10 37 61 109) := by decide +kernel

theorem check_1664_64 :
    Valid 9 1664 64 (encode 9 0 0 0 1 2 4 13 35) := by decide +kernel

theorem check_1728_64 :
    Valid 9 1728 64 (encode 9 0 0 0 2 7 20 28 64) := by decide +kernel

theorem check_1792_64 :
    Valid 9 1792 64 (encode 9 0 0 1 4 10 33 63 135) := by decide +kernel

theorem check_1856_64 :
    Valid 9 1856 64 (encode 9 2 2 5 8 39 68 117 200) := by decide +kernel

theorem check_1920_64 :
    Valid 9 1920 64 (encode 9 0 0 0 2 6 12 44 72) := by decide +kernel

theorem check_1984_64 :
    Valid 9 1984 64 (encode 9 0 0 2 6 20 36 67 124) := by decide +kernel

end Leech24.Counting.Fast.N9
