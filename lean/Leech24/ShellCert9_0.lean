import Leech24.CountKernel

/-!
# Arithmetic for 9-cycles on words 0 through 1023
-/
namespace Leech24.Counting.Fast.N9

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_0_64 :
    Valid 9 0 64 (encode 9 0 0 0 2 6 15 25 68) := by decide +kernel

theorem check_64_64 :
    Valid 9 64 64 (encode 9 0 0 1 4 9 23 61 89) := by decide +kernel

theorem check_128_64 :
    Valid 9 128 64 (encode 9 0 0 0 0 2 5 13 36) := by decide +kernel

theorem check_192_64 :
    Valid 9 192 64 (encode 9 0 0 1 0 3 11 18 63) := by decide +kernel

theorem check_256_64 :
    Valid 9 256 64 (encode 9 0 0 1 2 9 26 69 115) := by decide +kernel

theorem check_320_64 :
    Valid 9 320 64 (encode 9 0 0 5 17 23 52 90 176) := by decide +kernel

theorem check_384_64 :
    Valid 9 384 64 (encode 9 0 0 0 0 4 12 22 77) := by decide +kernel

theorem check_448_64 :
    Valid 9 448 64 (encode 9 0 0 1 5 12 30 62 109) := by decide +kernel

theorem check_512_64 :
    Valid 9 512 64 (encode 9 0 0 2 5 10 28 55 109) := by decide +kernel

theorem check_576_64 :
    Valid 9 576 64 (encode 9 3 0 1 8 13 39 83 163) := by decide +kernel

theorem check_640_64 :
    Valid 9 640 64 (encode 9 1 0 0 2 3 12 27 55) := by decide +kernel

theorem check_704_64 :
    Valid 9 704 64 (encode 9 0 1 1 2 4 9 47 100) := by decide +kernel

theorem check_768_64 :
    Valid 9 768 64 (encode 9 2 2 2 17 21 58 100 201) := by decide +kernel

theorem check_832_64 :
    Valid 9 832 64 (encode 9 2 5 5 18 35 64 129 260) := by decide +kernel

theorem check_896_64 :
    Valid 9 896 64 (encode 9 0 0 3 3 16 28 41 111) := by decide +kernel

theorem check_960_64 :
    Valid 9 960 64 (encode 9 1 1 4 9 12 38 66 167) := by decide +kernel

end Leech24.Counting.Fast.N9
