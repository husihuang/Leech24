import Leech24.FastIdentities
import Leech24.ShellCert25_0
import Leech24.ShellCert25_1
import Leech24.ShellCert25_2
import Leech24.ShellCert25_3

/-!
# All information words at the center of cycle length 25
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

namespace N25

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 400000

theorem check_0_64 :
    Valid 25 Data25.centerNum 0 64 (encode 25 0 0 0 1 0 0 0 0) :=
  copied test25 Fast.N25.check_0_64 (by decide +kernel)

theorem check_64_64 :
    Valid 25 Data25.centerNum 64 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_64_64 (by decide +kernel)

theorem check_128_64 :
    Valid 25 Data25.centerNum 128 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_128_64 (by decide +kernel)

theorem check_192_64 :
    Valid 25 Data25.centerNum 192 64 (encode 25 0 0 0 0 0 0 1 0) :=
  copied test25 Fast.N25.check_192_64 (by decide +kernel)

theorem check_256_64 :
    Valid 25 Data25.centerNum 256 64 (encode 25 0 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_256_64 (by decide +kernel)

theorem check_320_64 :
    Valid 25 Data25.centerNum 320 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_320_64 (by decide +kernel)

theorem check_384_64 :
    Valid 25 Data25.centerNum 384 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_384_64 (by decide +kernel)

theorem check_448_64 :
    Valid 25 Data25.centerNum 448 64 (encode 25 0 0 0 1 0 0 0 1) :=
  copied test25 Fast.N25.check_448_64 (by decide +kernel)

theorem check_512_64 :
    Valid 25 Data25.centerNum 512 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_512_64 (by decide +kernel)

theorem check_576_64 :
    Valid 25 Data25.centerNum 576 64 (encode 25 2 0 1 0 1 1 0 1) :=
  copied test25 Fast.N25.check_576_64 (by decide +kernel)

theorem check_640_64 :
    Valid 25 Data25.centerNum 640 64 (encode 25 0 0 0 0 0 0 2 0) :=
  copied test25 Fast.N25.check_640_64 (by decide +kernel)

theorem check_704_64 :
    Valid 25 Data25.centerNum 704 64 (encode 25 0 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_704_64 (by decide +kernel)

theorem check_768_64 :
    Valid 25 Data25.centerNum 768 64 (encode 25 0 0 0 0 0 1 0 0) :=
  copied test25 Fast.N25.check_768_64 (by decide +kernel)

theorem check_832_64 :
    Valid 25 Data25.centerNum 832 64 (encode 25 2 0 0 1 1 2 1 3) :=
  copied test25 Fast.N25.check_832_64 (by decide +kernel)

theorem check_896_64 :
    Valid 25 Data25.centerNum 896 64 (encode 25 0 0 0 0 0 1 2 0) :=
  copied test25 Fast.N25.check_896_64 (by decide +kernel)

theorem check_960_64 :
    Valid 25 Data25.centerNum 960 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_960_64 (by decide +kernel)

theorem check_1024_64 :
    Valid 25 Data25.centerNum 1024 64 (encode 25 0 0 0 0 0 1 0 1) :=
  copied test25 Fast.N25.check_1024_64 (by decide +kernel)

theorem check_1088_64 :
    Valid 25 Data25.centerNum 1088 64 (encode 25 0 0 0 0 0 1 1 0) :=
  copied test25 Fast.N25.check_1088_64 (by decide +kernel)

theorem check_1152_64 :
    Valid 25 Data25.centerNum 1152 64 (encode 25 0 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_1152_64 (by decide +kernel)

theorem check_1216_64 :
    Valid 25 Data25.centerNum 1216 64 (encode 25 0 0 0 0 0 1 1 0) :=
  copied test25 Fast.N25.check_1216_64 (by decide +kernel)

theorem check_1280_64 :
    Valid 25 Data25.centerNum 1280 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_1280_64 (by decide +kernel)

theorem check_1344_64 :
    Valid 25 Data25.centerNum 1344 64 (encode 25 2 1 1 1 2 2 3 4) :=
  copied test25 Fast.N25.check_1344_64 (by decide +kernel)

theorem check_1408_64 :
    Valid 25 Data25.centerNum 1408 64 (encode 25 0 0 0 1 0 1 0 0) :=
  copied test25 Fast.N25.check_1408_64 (by decide +kernel)

theorem check_1472_64 :
    Valid 25 Data25.centerNum 1472 64 (encode 25 0 0 0 0 1 0 0 0) :=
  copied test25 Fast.N25.check_1472_64 (by decide +kernel)

theorem check_1536_64 :
    Valid 25 Data25.centerNum 1536 64 (encode 25 0 0 0 0 0 0 1 0) :=
  copied test25 Fast.N25.check_1536_64 (by decide +kernel)

theorem check_1600_64 :
    Valid 25 Data25.centerNum 1600 64 (encode 25 0 1 1 0 2 2 1 2) :=
  copied test25 Fast.N25.check_1600_64 (by decide +kernel)

theorem check_1664_64 :
    Valid 25 Data25.centerNum 1664 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_1664_64 (by decide +kernel)

theorem check_1728_64 :
    Valid 25 Data25.centerNum 1728 64 (encode 25 1 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_1728_64 (by decide +kernel)

theorem check_1792_64 :
    Valid 25 Data25.centerNum 1792 64 (encode 25 4 0 2 0 1 0 3 4) :=
  copied test25 Fast.N25.check_1792_64 (by decide +kernel)

theorem check_1856_64 :
    Valid 25 Data25.centerNum 1856 64 (encode 25 8 3 0 1 0 3 4 6) :=
  copied test25 Fast.N25.check_1856_64 (by decide +kernel)

theorem check_1920_64 :
    Valid 25 Data25.centerNum 1920 64 (encode 25 0 0 0 0 1 1 0 0) :=
  copied test25 Fast.N25.check_1920_64 (by decide +kernel)

theorem check_1984_64 :
    Valid 25 Data25.centerNum 1984 64 (encode 25 0 0 0 0 1 3 1 4) :=
  copied test25 Fast.N25.check_1984_64 (by decide +kernel)

theorem check_2048_64 :
    Valid 25 Data25.centerNum 2048 64 (encode 25 0 0 0 1 0 0 0 0) :=
  copied test25 Fast.N25.check_2048_64 (by decide +kernel)

theorem check_2112_64 :
    Valid 25 Data25.centerNum 2112 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2112_64 (by decide +kernel)

theorem check_2176_64 :
    Valid 25 Data25.centerNum 2176 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2176_64 (by decide +kernel)

theorem check_2240_64 :
    Valid 25 Data25.centerNum 2240 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2240_64 (by decide +kernel)

theorem check_2304_64 :
    Valid 25 Data25.centerNum 2304 64 (encode 25 0 0 0 0 0 0 1 0) :=
  copied test25 Fast.N25.check_2304_64 (by decide +kernel)

theorem check_2368_64 :
    Valid 25 Data25.centerNum 2368 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2368_64 (by decide +kernel)

theorem check_2432_64 :
    Valid 25 Data25.centerNum 2432 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2432_64 (by decide +kernel)

theorem check_2496_64 :
    Valid 25 Data25.centerNum 2496 64 (encode 25 1 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2496_64 (by decide +kernel)

theorem check_2560_64 :
    Valid 25 Data25.centerNum 2560 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_2560_64 (by decide +kernel)

theorem check_2624_64 :
    Valid 25 Data25.centerNum 2624 64 (encode 25 0 0 0 0 0 1 0 0) :=
  copied test25 Fast.N25.check_2624_64 (by decide +kernel)

theorem check_2688_64 :
    Valid 25 Data25.centerNum 2688 64 (encode 25 0 0 0 0 1 0 0 1) :=
  copied test25 Fast.N25.check_2688_64 (by decide +kernel)

theorem check_2752_64 :
    Valid 25 Data25.centerNum 2752 64 (encode 25 0 0 0 0 0 0 1 0) :=
  copied test25 Fast.N25.check_2752_64 (by decide +kernel)

theorem check_2816_64 :
    Valid 25 Data25.centerNum 2816 64 (encode 25 0 0 0 0 0 0 0 3) :=
  copied test25 Fast.N25.check_2816_64 (by decide +kernel)

theorem check_2880_64 :
    Valid 25 Data25.centerNum 2880 64 (encode 25 0 0 0 0 2 0 1 2) :=
  copied test25 Fast.N25.check_2880_64 (by decide +kernel)

theorem check_2944_64 :
    Valid 25 Data25.centerNum 2944 64 (encode 25 0 0 0 0 0 0 2 0) :=
  copied test25 Fast.N25.check_2944_64 (by decide +kernel)

theorem check_3008_64 :
    Valid 25 Data25.centerNum 3008 64 (encode 25 0 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_3008_64 (by decide +kernel)

theorem check_3072_64 :
    Valid 25 Data25.centerNum 3072 64 (encode 25 0 0 0 0 0 0 1 0) :=
  copied test25 Fast.N25.check_3072_64 (by decide +kernel)

theorem check_3136_64 :
    Valid 25 Data25.centerNum 3136 64 (encode 25 0 0 0 0 0 1 0 1) :=
  copied test25 Fast.N25.check_3136_64 (by decide +kernel)

theorem check_3200_64 :
    Valid 25 Data25.centerNum 3200 64 (encode 25 0 0 0 0 0 0 0 3) :=
  copied test25 Fast.N25.check_3200_64 (by decide +kernel)

theorem check_3264_64 :
    Valid 25 Data25.centerNum 3264 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_3264_64 (by decide +kernel)

theorem check_3328_64 :
    Valid 25 Data25.centerNum 3328 64 (encode 25 0 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_3328_64 (by decide +kernel)

theorem check_3392_64 :
    Valid 25 Data25.centerNum 3392 64 (encode 25 0 0 0 1 0 1 3 2) :=
  copied test25 Fast.N25.check_3392_64 (by decide +kernel)

theorem check_3456_64 :
    Valid 25 Data25.centerNum 3456 64 (encode 25 0 0 0 0 1 1 0 0) :=
  copied test25 Fast.N25.check_3456_64 (by decide +kernel)

theorem check_3520_64 :
    Valid 25 Data25.centerNum 3520 64 (encode 25 0 0 0 0 0 1 0 1) :=
  copied test25 Fast.N25.check_3520_64 (by decide +kernel)

theorem check_3584_64 :
    Valid 25 Data25.centerNum 3584 64 (encode 25 0 0 0 0 0 0 0 1) :=
  copied test25 Fast.N25.check_3584_64 (by decide +kernel)

theorem check_3648_64 :
    Valid 25 Data25.centerNum 3648 64 (encode 25 0 0 0 0 1 0 0 2) :=
  copied test25 Fast.N25.check_3648_64 (by decide +kernel)

theorem check_3712_64 :
    Valid 25 Data25.centerNum 3712 64 (encode 25 0 0 0 0 0 0 0 0) :=
  copied test25 Fast.N25.check_3712_64 (by decide +kernel)

theorem check_3776_64 :
    Valid 25 Data25.centerNum 3776 64 (encode 25 0 0 0 1 0 0 0 0) :=
  copied test25 Fast.N25.check_3776_64 (by decide +kernel)

theorem check_3840_64 :
    Valid 25 Data25.centerNum 3840 64 (encode 25 1 0 0 0 0 0 0 2) :=
  copied test25 Fast.N25.check_3840_64 (by decide +kernel)

theorem check_3904_64 :
    Valid 25 Data25.centerNum 3904 64 (encode 25 0 0 0 0 0 0 3 4) :=
  copied test25 Fast.N25.check_3904_64 (by decide +kernel)

theorem check_3968_64 :
    Valid 25 Data25.centerNum 3968 64 (encode 25 0 0 0 0 0 0 1 1) :=
  copied test25 Fast.N25.check_3968_64 (by decide +kernel)

theorem check_4032_64 :
    Valid 25 Data25.centerNum 4032 64 (encode 25 4 0 0 1 0 0 1 0) :=
  copied test25 Fast.N25.check_4032_64 (by decide +kernel)

theorem check_0_128 :
    Valid 25 Data25.centerNum 0 128 (encode 25 0 0 0 1 0 0 0 0) :=
  joined check_0_64 check_64_64 (by decide) (by decide) (by decide +kernel)

theorem check_128_128 :
    Valid 25 Data25.centerNum 128 128 (encode 25 0 0 0 0 0 0 1 0) :=
  joined check_128_64 check_192_64 (by decide) (by decide) (by decide +kernel)

theorem check_256_128 :
    Valid 25 Data25.centerNum 256 128 (encode 25 0 0 0 0 0 0 0 1) :=
  joined check_256_64 check_320_64 (by decide) (by decide) (by decide +kernel)

theorem check_384_128 :
    Valid 25 Data25.centerNum 384 128 (encode 25 0 0 0 1 0 0 0 1) :=
  joined check_384_64 check_448_64 (by decide) (by decide) (by decide +kernel)

theorem check_512_128 :
    Valid 25 Data25.centerNum 512 128 (encode 25 2 0 1 0 1 1 0 1) :=
  joined check_512_64 check_576_64 (by decide) (by decide) (by decide +kernel)

theorem check_640_128 :
    Valid 25 Data25.centerNum 640 128 (encode 25 0 0 0 0 0 0 2 1) :=
  joined check_640_64 check_704_64 (by decide) (by decide) (by decide +kernel)

theorem check_768_128 :
    Valid 25 Data25.centerNum 768 128 (encode 25 2 0 0 1 1 3 1 3) :=
  joined check_768_64 check_832_64 (by decide) (by decide) (by decide +kernel)

theorem check_896_128 :
    Valid 25 Data25.centerNum 896 128 (encode 25 0 0 0 0 0 1 2 0) :=
  joined check_896_64 check_960_64 (by decide) (by decide) (by decide +kernel)

theorem check_0_256 :
    Valid 25 Data25.centerNum 0 256 (encode 25 0 0 0 1 0 0 1 0) :=
  joined check_0_128 check_128_128 (by decide) (by decide) (by decide +kernel)

theorem check_256_256 :
    Valid 25 Data25.centerNum 256 256 (encode 25 0 0 0 1 0 0 0 2) :=
  joined check_256_128 check_384_128 (by decide) (by decide) (by decide +kernel)

theorem check_512_256 :
    Valid 25 Data25.centerNum 512 256 (encode 25 2 0 1 0 1 1 2 2) :=
  joined check_512_128 check_640_128 (by decide) (by decide) (by decide +kernel)

theorem check_768_256 :
    Valid 25 Data25.centerNum 768 256 (encode 25 2 0 0 1 1 4 3 3) :=
  joined check_768_128 check_896_128 (by decide) (by decide) (by decide +kernel)

theorem check_0_512 :
    Valid 25 Data25.centerNum 0 512 (encode 25 0 0 0 2 0 0 1 2) :=
  joined check_0_256 check_256_256 (by decide) (by decide) (by decide +kernel)

theorem check_512_512 :
    Valid 25 Data25.centerNum 512 512 (encode 25 4 0 1 1 2 5 5 5) :=
  joined check_512_256 check_768_256 (by decide) (by decide) (by decide +kernel)

theorem check_0_1024 :
    Valid 25 Data25.centerNum 0 1024 (encode 25 4 0 1 3 2 5 6 7) :=
  joined check_0_512 check_512_512 (by decide) (by decide) (by decide +kernel)

theorem check_1024_128 :
    Valid 25 Data25.centerNum 1024 128 (encode 25 0 0 0 0 0 2 1 1) :=
  joined check_1024_64 check_1088_64 (by decide) (by decide) (by decide +kernel)

theorem check_1152_128 :
    Valid 25 Data25.centerNum 1152 128 (encode 25 0 0 0 0 0 1 1 1) :=
  joined check_1152_64 check_1216_64 (by decide) (by decide) (by decide +kernel)

theorem check_1280_128 :
    Valid 25 Data25.centerNum 1280 128 (encode 25 2 1 1 1 2 2 3 4) :=
  joined check_1280_64 check_1344_64 (by decide) (by decide) (by decide +kernel)

theorem check_1408_128 :
    Valid 25 Data25.centerNum 1408 128 (encode 25 0 0 0 1 1 1 0 0) :=
  joined check_1408_64 check_1472_64 (by decide) (by decide) (by decide +kernel)

theorem check_1536_128 :
    Valid 25 Data25.centerNum 1536 128 (encode 25 0 1 1 0 2 2 2 2) :=
  joined check_1536_64 check_1600_64 (by decide) (by decide) (by decide +kernel)

theorem check_1664_128 :
    Valid 25 Data25.centerNum 1664 128 (encode 25 1 0 0 0 0 0 0 1) :=
  joined check_1664_64 check_1728_64 (by decide) (by decide) (by decide +kernel)

theorem check_1792_128 :
    Valid 25 Data25.centerNum 1792 128 (encode 25 12 3 2 1 1 3 7 10) :=
  joined check_1792_64 check_1856_64 (by decide) (by decide) (by decide +kernel)

theorem check_1920_128 :
    Valid 25 Data25.centerNum 1920 128 (encode 25 0 0 0 0 2 4 1 4) :=
  joined check_1920_64 check_1984_64 (by decide) (by decide) (by decide +kernel)

theorem check_1024_256 :
    Valid 25 Data25.centerNum 1024 256 (encode 25 0 0 0 0 0 3 2 2) :=
  joined check_1024_128 check_1152_128 (by decide) (by decide) (by decide +kernel)

theorem check_1280_256 :
    Valid 25 Data25.centerNum 1280 256 (encode 25 2 1 1 2 3 3 3 4) :=
  joined check_1280_128 check_1408_128 (by decide) (by decide) (by decide +kernel)

theorem check_1536_256 :
    Valid 25 Data25.centerNum 1536 256 (encode 25 1 1 1 0 2 2 2 3) :=
  joined check_1536_128 check_1664_128 (by decide) (by decide) (by decide +kernel)

theorem check_1792_256 :
    Valid 25 Data25.centerNum 1792 256 (encode 25 12 3 2 1 3 7 8 14) :=
  joined check_1792_128 check_1920_128 (by decide) (by decide) (by decide +kernel)

theorem check_1024_512 :
    Valid 25 Data25.centerNum 1024 512 (encode 25 2 1 1 2 3 6 5 6) :=
  joined check_1024_256 check_1280_256 (by decide) (by decide) (by decide +kernel)

theorem check_1536_512 :
    Valid 25 Data25.centerNum 1536 512 (encode 25 13 4 3 1 5 9 10 17) :=
  joined check_1536_256 check_1792_256 (by decide) (by decide) (by decide +kernel)

theorem check_1024_1024 :
    Valid 25 Data25.centerNum 1024 1024 (encode 25 15 5 4 3 8 15 15 23) :=
  joined check_1024_512 check_1536_512 (by decide) (by decide) (by decide +kernel)

theorem check_2048_128 :
    Valid 25 Data25.centerNum 2048 128 (encode 25 0 0 0 1 0 0 0 0) :=
  joined check_2048_64 check_2112_64 (by decide) (by decide) (by decide +kernel)

theorem check_2176_128 :
    Valid 25 Data25.centerNum 2176 128 (encode 25 0 0 0 0 0 0 0 0) :=
  joined check_2176_64 check_2240_64 (by decide) (by decide) (by decide +kernel)

theorem check_2304_128 :
    Valid 25 Data25.centerNum 2304 128 (encode 25 0 0 0 0 0 0 1 0) :=
  joined check_2304_64 check_2368_64 (by decide) (by decide) (by decide +kernel)

theorem check_2432_128 :
    Valid 25 Data25.centerNum 2432 128 (encode 25 1 0 0 0 0 0 0 0) :=
  joined check_2432_64 check_2496_64 (by decide) (by decide) (by decide +kernel)

theorem check_2560_128 :
    Valid 25 Data25.centerNum 2560 128 (encode 25 0 0 0 0 0 1 0 0) :=
  joined check_2560_64 check_2624_64 (by decide) (by decide) (by decide +kernel)

theorem check_2688_128 :
    Valid 25 Data25.centerNum 2688 128 (encode 25 0 0 0 0 1 0 1 1) :=
  joined check_2688_64 check_2752_64 (by decide) (by decide) (by decide +kernel)

theorem check_2816_128 :
    Valid 25 Data25.centerNum 2816 128 (encode 25 0 0 0 0 2 0 1 5) :=
  joined check_2816_64 check_2880_64 (by decide) (by decide) (by decide +kernel)

theorem check_2944_128 :
    Valid 25 Data25.centerNum 2944 128 (encode 25 0 0 0 0 0 0 2 1) :=
  joined check_2944_64 check_3008_64 (by decide) (by decide) (by decide +kernel)

theorem check_2048_256 :
    Valid 25 Data25.centerNum 2048 256 (encode 25 0 0 0 1 0 0 0 0) :=
  joined check_2048_128 check_2176_128 (by decide) (by decide) (by decide +kernel)

theorem check_2304_256 :
    Valid 25 Data25.centerNum 2304 256 (encode 25 1 0 0 0 0 0 1 0) :=
  joined check_2304_128 check_2432_128 (by decide) (by decide) (by decide +kernel)

theorem check_2560_256 :
    Valid 25 Data25.centerNum 2560 256 (encode 25 0 0 0 0 1 1 1 1) :=
  joined check_2560_128 check_2688_128 (by decide) (by decide) (by decide +kernel)

theorem check_2816_256 :
    Valid 25 Data25.centerNum 2816 256 (encode 25 0 0 0 0 2 0 3 6) :=
  joined check_2816_128 check_2944_128 (by decide) (by decide) (by decide +kernel)

theorem check_2048_512 :
    Valid 25 Data25.centerNum 2048 512 (encode 25 1 0 0 1 0 0 1 0) :=
  joined check_2048_256 check_2304_256 (by decide) (by decide) (by decide +kernel)

theorem check_2560_512 :
    Valid 25 Data25.centerNum 2560 512 (encode 25 0 0 0 0 3 1 4 7) :=
  joined check_2560_256 check_2816_256 (by decide) (by decide) (by decide +kernel)

theorem check_2048_1024 :
    Valid 25 Data25.centerNum 2048 1024 (encode 25 1 0 0 1 3 1 5 7) :=
  joined check_2048_512 check_2560_512 (by decide) (by decide) (by decide +kernel)

theorem check_3072_128 :
    Valid 25 Data25.centerNum 3072 128 (encode 25 0 0 0 0 0 1 1 1) :=
  joined check_3072_64 check_3136_64 (by decide) (by decide) (by decide +kernel)

theorem check_3200_128 :
    Valid 25 Data25.centerNum 3200 128 (encode 25 0 0 0 0 0 0 0 3) :=
  joined check_3200_64 check_3264_64 (by decide) (by decide) (by decide +kernel)

theorem check_3328_128 :
    Valid 25 Data25.centerNum 3328 128 (encode 25 0 0 0 1 0 1 3 3) :=
  joined check_3328_64 check_3392_64 (by decide) (by decide) (by decide +kernel)

theorem check_3456_128 :
    Valid 25 Data25.centerNum 3456 128 (encode 25 0 0 0 0 1 2 0 1) :=
  joined check_3456_64 check_3520_64 (by decide) (by decide) (by decide +kernel)

theorem check_3584_128 :
    Valid 25 Data25.centerNum 3584 128 (encode 25 0 0 0 0 1 0 0 3) :=
  joined check_3584_64 check_3648_64 (by decide) (by decide) (by decide +kernel)

theorem check_3712_128 :
    Valid 25 Data25.centerNum 3712 128 (encode 25 0 0 0 1 0 0 0 0) :=
  joined check_3712_64 check_3776_64 (by decide) (by decide) (by decide +kernel)

theorem check_3840_128 :
    Valid 25 Data25.centerNum 3840 128 (encode 25 1 0 0 0 0 0 3 6) :=
  joined check_3840_64 check_3904_64 (by decide) (by decide) (by decide +kernel)

theorem check_3968_128 :
    Valid 25 Data25.centerNum 3968 128 (encode 25 4 0 0 1 0 0 2 1) :=
  joined check_3968_64 check_4032_64 (by decide) (by decide) (by decide +kernel)

theorem check_3072_256 :
    Valid 25 Data25.centerNum 3072 256 (encode 25 0 0 0 0 0 1 1 4) :=
  joined check_3072_128 check_3200_128 (by decide) (by decide) (by decide +kernel)

theorem check_3328_256 :
    Valid 25 Data25.centerNum 3328 256 (encode 25 0 0 0 1 1 3 3 4) :=
  joined check_3328_128 check_3456_128 (by decide) (by decide) (by decide +kernel)

theorem check_3584_256 :
    Valid 25 Data25.centerNum 3584 256 (encode 25 0 0 0 1 1 0 0 3) :=
  joined check_3584_128 check_3712_128 (by decide) (by decide) (by decide +kernel)

theorem check_3840_256 :
    Valid 25 Data25.centerNum 3840 256 (encode 25 5 0 0 1 0 0 5 7) :=
  joined check_3840_128 check_3968_128 (by decide) (by decide) (by decide +kernel)

theorem check_3072_512 :
    Valid 25 Data25.centerNum 3072 512 (encode 25 0 0 0 1 1 4 4 8) :=
  joined check_3072_256 check_3328_256 (by decide) (by decide) (by decide +kernel)

theorem check_3584_512 :
    Valid 25 Data25.centerNum 3584 512 (encode 25 5 0 0 2 1 0 5 10) :=
  joined check_3584_256 check_3840_256 (by decide) (by decide) (by decide +kernel)

theorem check_3072_1024 :
    Valid 25 Data25.centerNum 3072 1024 (encode 25 5 0 0 3 2 4 9 18) :=
  joined check_3072_512 check_3584_512 (by decide) (by decide) (by decide +kernel)

theorem check_0_2048 :
    Valid 25 Data25.centerNum 0 2048 (encode 25 19 5 5 6 10 20 21 30) :=
  joined check_0_1024 check_1024_1024 (by decide) (by decide) (by decide +kernel)

theorem check_2048_2048 :
    Valid 25 Data25.centerNum 2048 2048 (encode 25 6 0 0 4 5 5 14 25) :=
  joined check_2048_1024 check_3072_1024 (by decide) (by decide) (by decide +kernel)

theorem check_0_4096 :
    Valid 25 Data25.centerNum 0 4096 (encode 25 25 5 5 10 15 25 35 55) :=
  joined check_0_2048 check_2048_2048 (by decide) (by decide) (by decide +kernel)

end N25

end
end Leech24.Counting
