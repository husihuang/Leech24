import Leech24.CountKernel

/-!
# Arithmetic for 7-cycles on words 0 through 1023
-/
namespace Leech24.Counting.Fast.N7

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_0_64 :
    Valid 7 0 64 (encode 7 0 0 0 2 2 12 50 112) := by decide +kernel

theorem check_64_64 :
    Valid 7 64 64 (encode 7 0 0 2 6 9 33 98 235) := by decide +kernel

theorem check_128_64 :
    Valid 7 128 64 (encode 7 0 0 1 3 11 44 86 235) := by decide +kernel

theorem check_192_64 :
    Valid 7 192 64 (encode 7 0 0 1 8 33 81 190 417) := by decide +kernel

theorem check_256_64 :
    Valid 7 256 64 (encode 7 0 0 0 1 4 15 47 98) := by decide +kernel

theorem check_320_64 :
    Valid 7 320 64 (encode 7 0 0 0 1 10 21 74 176) := by decide +kernel

theorem check_384_64 :
    Valid 7 384 64 (encode 7 0 0 1 1 7 27 69 181) := by decide +kernel

theorem check_448_64 :
    Valid 7 448 64 (encode 7 0 0 0 3 15 39 125 298) := by decide +kernel

theorem check_512_64 :
    Valid 7 512 64 (encode 7 0 1 2 4 20 37 119 258) := by decide +kernel

theorem check_576_64 :
    Valid 7 576 64 (encode 7 0 1 1 11 24 82 184 405) := by decide +kernel

theorem check_640_64 :
    Valid 7 640 64 (encode 7 0 0 4 8 33 65 187 417) := by decide +kernel

theorem check_704_64 :
    Valid 7 704 64 (encode 7 0 0 5 16 52 143 300 625) := by decide +kernel

theorem check_768_64 :
    Valid 7 768 64 (encode 7 0 0 0 8 17 33 90 216) := by decide +kernel

theorem check_832_64 :
    Valid 7 832 64 (encode 7 0 0 2 6 22 61 150 334) := by decide +kernel

theorem check_896_64 :
    Valid 7 896 64 (encode 7 0 0 1 10 20 62 144 331) := by decide +kernel

theorem check_960_64 :
    Valid 7 960 64 (encode 7 3 1 6 14 32 91 224 459) := by decide +kernel

end Leech24.Counting.Fast.N7
