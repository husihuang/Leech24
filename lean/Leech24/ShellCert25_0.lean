import Leech24.CountKernel

/-!
# Arithmetic for 25-cycles on words 0 through 1023
-/
namespace Leech24.Counting.Fast.N25

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 64000000

theorem check_0_64 :
    Valid 25 0 64 (encode 25 0 0 0 1 0 0 0 0) := by decide +kernel

theorem check_64_64 :
    Valid 25 64 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_128_64 :
    Valid 25 128 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_192_64 :
    Valid 25 192 64 (encode 25 0 0 0 0 0 0 1 0) := by decide +kernel

theorem check_256_64 :
    Valid 25 256 64 (encode 25 0 0 0 0 0 0 0 1) := by decide +kernel

theorem check_320_64 :
    Valid 25 320 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_384_64 :
    Valid 25 384 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_448_64 :
    Valid 25 448 64 (encode 25 0 0 0 1 0 0 0 1) := by decide +kernel

theorem check_512_64 :
    Valid 25 512 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

theorem check_576_64 :
    Valid 25 576 64 (encode 25 2 0 1 0 1 1 0 1) := by decide +kernel

theorem check_640_64 :
    Valid 25 640 64 (encode 25 0 0 0 0 0 0 2 0) := by decide +kernel

theorem check_704_64 :
    Valid 25 704 64 (encode 25 0 0 0 0 0 0 0 1) := by decide +kernel

theorem check_768_64 :
    Valid 25 768 64 (encode 25 0 0 0 0 0 1 0 0) := by decide +kernel

theorem check_832_64 :
    Valid 25 832 64 (encode 25 2 0 0 1 1 2 1 3) := by decide +kernel

theorem check_896_64 :
    Valid 25 896 64 (encode 25 0 0 0 0 0 1 2 0) := by decide +kernel

theorem check_960_64 :
    Valid 25 960 64 (encode 25 0 0 0 0 0 0 0 0) := by decide +kernel

end Leech24.Counting.Fast.N25
