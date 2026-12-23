import Leech24.CountKernel

/-!
# Arithmetic for 7-cycles on words 1024 through 2047
-/
namespace Leech24.Counting.Fast.N7

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_1024_64 :
    Valid 7 1024 64 (encode 7 0 0 0 1 7 25 62 177) := by decide +kernel

theorem check_1088_64 :
    Valid 7 1088 64 (encode 7 0 0 0 6 22 52 138 318) := by decide +kernel

theorem check_1152_64 :
    Valid 7 1152 64 (encode 7 0 0 0 9 15 58 133 324) := by decide +kernel

theorem check_1216_64 :
    Valid 7 1216 64 (encode 7 0 2 5 14 49 116 250 526) := by decide +kernel

theorem check_1280_64 :
    Valid 7 1280 64 (encode 7 0 0 1 2 4 5 31 90) := by decide +kernel

theorem check_1344_64 :
    Valid 7 1344 64 (encode 7 0 0 0 2 7 23 73 191) := by decide +kernel

theorem check_1408_64 :
    Valid 7 1408 64 (encode 7 0 0 0 2 9 20 74 192) := by decide +kernel

theorem check_1472_64 :
    Valid 7 1472 64 (encode 7 0 0 0 6 24 66 159 368) := by decide +kernel

theorem check_1536_64 :
    Valid 7 1536 64 (encode 7 0 0 1 1 17 40 110 272) := by decide +kernel

theorem check_1600_64 :
    Valid 7 1600 64 (encode 7 0 1 1 12 35 89 214 469) := by decide +kernel

theorem check_1664_64 :
    Valid 7 1664 64 (encode 7 0 2 2 8 33 95 215 465) := by decide +kernel

theorem check_1728_64 :
    Valid 7 1728 64 (encode 7 1 1 12 31 69 162 351 744) := by decide +kernel

theorem check_1792_64 :
    Valid 7 1792 64 (encode 7 0 0 0 4 8 33 75 190) := by decide +kernel

theorem check_1856_64 :
    Valid 7 1856 64 (encode 7 0 0 2 11 19 50 134 344) := by decide +kernel

theorem check_1920_64 :
    Valid 7 1920 64 (encode 7 0 0 2 5 19 62 144 331) := by decide +kernel

theorem check_1984_64 :
    Valid 7 1984 64 (encode 7 0 0 0 14 34 101 246 552) := by decide +kernel

end Leech24.Counting.Fast.N7
