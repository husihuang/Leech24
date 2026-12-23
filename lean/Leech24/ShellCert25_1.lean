import Leech24.CountKernel

/-!
# Arithmetic for 25-cycles on words 1024 through 2047
-/
namespace Leech24.Counting.Fast.N25

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_1024_64 :
    Valid 25 1024 64 (encode 25 0 0 0 0 0 1 0 1) := by decide +kernel

theorem check_1088_64 :
    Valid 25 1088 64 (encode 25 0 0 0 0 0 1 1 0) := by decide +kernel

theorem check_1152_64 :
    Valid 25 1152 64 (encode 25 0 0 0 0 0 0 0 1) := by decide +kernel

theorem check_1216_64 :
    Valid 25 1216 64 (encode 25 0 0 0 0 0 1 1 0) := by decide +kernel

theorem check_1280_64 :
    Valid 25 1280 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_1344_64 :
    Valid 25 1344 64 (encode 25 2 1 1 1 2 2 3 4) := by decide +kernel

theorem check_1408_64 :
    Valid 25 1408 64 (encode 25 0 0 0 1 0 1 0 0) := by decide +kernel

theorem check_1472_64 :
    Valid 25 1472 64 (encode 25 0 0 0 0 1 0 0 0) := by decide +kernel

theorem check_1536_64 :
    Valid 25 1536 64 (encode 25 0 0 0 0 0 0 1 0) := by decide +kernel

theorem check_1600_64 :
    Valid 25 1600 64 (encode 25 0 1 1 0 2 2 1 2) := by decide +kernel

theorem check_1664_64 :
    Valid 25 1664 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_1728_64 :
    Valid 25 1728 64 (encode 25 1 0 0 0 0 0 0 1) := by decide +kernel

theorem check_1792_64 :
    Valid 25 1792 64 (encode 25 4 0 2 0 1 0 3 4) := by decide +kernel

theorem check_1856_64 :
    Valid 25 1856 64 (encode 25 8 3 0 1 0 3 4 6) := by decide +kernel

theorem check_1920_64 :
    Valid 25 1920 64 (encode 25 0 0 0 0 1 1 0 0) := by decide +kernel

theorem check_1984_64 :
    Valid 25 1984 64 (encode 25 0 0 0 0 1 3 1 4) := by decide +kernel

end Leech24.Counting.Fast.N25
