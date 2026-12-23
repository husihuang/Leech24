import Leech24.FastIdentities
import Leech24.ShellCert9_0
import Leech24.ShellCert9_1
import Leech24.ShellCert9_2
import Leech24.ShellCert9_3

/-!
# All information words at the center of cycle length 9
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

namespace N9

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 400000

theorem check_0_64 :
    Valid 9 Data9.centerNum 0 64 (encode 9 0 0 0 2 6 15 25 68) :=
  copied test9 Fast.N9.check_0_64 (by decide +kernel)

theorem check_64_64 :
    Valid 9 Data9.centerNum 64 64 (encode 9 0 0 1 4 9 23 61 89) :=
  copied test9 Fast.N9.check_64_64 (by decide +kernel)

theorem check_128_64 :
    Valid 9 Data9.centerNum 128 64 (encode 9 0 0 0 0 2 5 13 36) :=
  copied test9 Fast.N9.check_128_64 (by decide +kernel)

theorem check_192_64 :
    Valid 9 Data9.centerNum 192 64 (encode 9 0 0 1 0 3 11 18 63) :=
  copied test9 Fast.N9.check_192_64 (by decide +kernel)

theorem check_256_64 :
    Valid 9 Data9.centerNum 256 64 (encode 9 0 0 1 2 9 26 69 115) :=
  copied test9 Fast.N9.check_256_64 (by decide +kernel)

theorem check_320_64 :
    Valid 9 Data9.centerNum 320 64 (encode 9 0 0 5 17 23 52 90 176) :=
  copied test9 Fast.N9.check_320_64 (by decide +kernel)

theorem check_384_64 :
    Valid 9 Data9.centerNum 384 64 (encode 9 0 0 0 0 4 12 22 77) :=
  copied test9 Fast.N9.check_384_64 (by decide +kernel)

theorem check_448_64 :
    Valid 9 Data9.centerNum 448 64 (encode 9 0 0 1 5 12 30 62 109) :=
  copied test9 Fast.N9.check_448_64 (by decide +kernel)

theorem check_512_64 :
    Valid 9 Data9.centerNum 512 64 (encode 9 0 0 2 5 10 28 55 109) :=
  copied test9 Fast.N9.check_512_64 (by decide +kernel)

theorem check_576_64 :
    Valid 9 Data9.centerNum 576 64 (encode 9 3 0 1 8 13 39 83 163) :=
  copied test9 Fast.N9.check_576_64 (by decide +kernel)

theorem check_640_64 :
    Valid 9 Data9.centerNum 640 64 (encode 9 1 0 0 2 3 12 27 55) :=
  copied test9 Fast.N9.check_640_64 (by decide +kernel)

theorem check_704_64 :
    Valid 9 Data9.centerNum 704 64 (encode 9 0 1 1 2 4 9 47 100) :=
  copied test9 Fast.N9.check_704_64 (by decide +kernel)

theorem check_768_64 :
    Valid 9 Data9.centerNum 768 64 (encode 9 2 2 2 17 21 58 100 201) :=
  copied test9 Fast.N9.check_768_64 (by decide +kernel)

theorem check_832_64 :
    Valid 9 Data9.centerNum 832 64 (encode 9 2 5 5 18 35 64 129 260) :=
  copied test9 Fast.N9.check_832_64 (by decide +kernel)

theorem check_896_64 :
    Valid 9 Data9.centerNum 896 64 (encode 9 0 0 3 3 16 28 41 111) :=
  copied test9 Fast.N9.check_896_64 (by decide +kernel)

theorem check_960_64 :
    Valid 9 Data9.centerNum 960 64 (encode 9 1 1 4 9 12 38 66 167) :=
  copied test9 Fast.N9.check_960_64 (by decide +kernel)

theorem check_1024_64 :
    Valid 9 Data9.centerNum 1024 64 (encode 9 0 0 0 1 0 7 10 28) :=
  copied test9 Fast.N9.check_1024_64 (by decide +kernel)

theorem check_1088_64 :
    Valid 9 Data9.centerNum 1088 64 (encode 9 0 0 3 3 5 14 35 68) :=
  copied test9 Fast.N9.check_1088_64 (by decide +kernel)

theorem check_1152_64 :
    Valid 9 Data9.centerNum 1152 64 (encode 9 0 0 0 0 1 1 4 14) :=
  copied test9 Fast.N9.check_1152_64 (by decide +kernel)

theorem check_1216_64 :
    Valid 9 Data9.centerNum 1216 64 (encode 9 0 0 0 1 4 5 12 46) :=
  copied test9 Fast.N9.check_1216_64 (by decide +kernel)

theorem check_1280_64 :
    Valid 9 Data9.centerNum 1280 64 (encode 9 1 1 2 3 11 14 30 76) :=
  copied test9 Fast.N9.check_1280_64 (by decide +kernel)

theorem check_1344_64 :
    Valid 9 Data9.centerNum 1344 64 (encode 9 1 2 3 6 11 34 69 148) :=
  copied test9 Fast.N9.check_1344_64 (by decide +kernel)

theorem check_1408_64 :
    Valid 9 Data9.centerNum 1408 64 (encode 9 0 0 0 1 2 4 17 36) :=
  copied test9 Fast.N9.check_1408_64 (by decide +kernel)

theorem check_1472_64 :
    Valid 9 Data9.centerNum 1472 64 (encode 9 2 0 1 1 6 21 35 87) :=
  copied test9 Fast.N9.check_1472_64 (by decide +kernel)

theorem check_1536_64 :
    Valid 9 Data9.centerNum 1536 64 (encode 9 0 0 1 1 5 19 37 84) :=
  copied test9 Fast.N9.check_1536_64 (by decide +kernel)

theorem check_1600_64 :
    Valid 9 Data9.centerNum 1600 64 (encode 9 0 0 1 5 10 37 61 109) :=
  copied test9 Fast.N9.check_1600_64 (by decide +kernel)

theorem check_1664_64 :
    Valid 9 Data9.centerNum 1664 64 (encode 9 0 0 0 1 2 4 13 35) :=
  copied test9 Fast.N9.check_1664_64 (by decide +kernel)

theorem check_1728_64 :
    Valid 9 Data9.centerNum 1728 64 (encode 9 0 0 0 2 7 20 28 64) :=
  copied test9 Fast.N9.check_1728_64 (by decide +kernel)

theorem check_1792_64 :
    Valid 9 Data9.centerNum 1792 64 (encode 9 0 0 1 4 10 33 63 135) :=
  copied test9 Fast.N9.check_1792_64 (by decide +kernel)

theorem check_1856_64 :
    Valid 9 Data9.centerNum 1856 64 (encode 9 2 2 5 8 39 68 117 200) :=
  copied test9 Fast.N9.check_1856_64 (by decide +kernel)

theorem check_1920_64 :
    Valid 9 Data9.centerNum 1920 64 (encode 9 0 0 0 2 6 12 44 72) :=
  copied test9 Fast.N9.check_1920_64 (by decide +kernel)

theorem check_1984_64 :
    Valid 9 Data9.centerNum 1984 64 (encode 9 0 0 2 6 20 36 67 124) :=
  copied test9 Fast.N9.check_1984_64 (by decide +kernel)

theorem check_2048_64 :
    Valid 9 Data9.centerNum 2048 64 (encode 9 0 0 2 4 7 11 33 65) :=
  copied test9 Fast.N9.check_2048_64 (by decide +kernel)

theorem check_2112_64 :
    Valid 9 Data9.centerNum 2112 64 (encode 9 0 1 0 1 6 18 30 62) :=
  copied test9 Fast.N9.check_2112_64 (by decide +kernel)

theorem check_2176_64 :
    Valid 9 Data9.centerNum 2176 64 (encode 9 0 0 0 0 2 3 10 22) :=
  copied test9 Fast.N9.check_2176_64 (by decide +kernel)

theorem check_2240_64 :
    Valid 9 Data9.centerNum 2240 64 (encode 9 0 0 1 1 4 5 12 46) :=
  copied test9 Fast.N9.check_2240_64 (by decide +kernel)

theorem check_2304_64 :
    Valid 9 Data9.centerNum 2304 64 (encode 9 0 0 1 3 16 28 69 103) :=
  copied test9 Fast.N9.check_2304_64 (by decide +kernel)

theorem check_2368_64 :
    Valid 9 Data9.centerNum 2368 64 (encode 9 1 1 3 5 20 32 60 146) :=
  copied test9 Fast.N9.check_2368_64 (by decide +kernel)

theorem check_2432_64 :
    Valid 9 Data9.centerNum 2432 64 (encode 9 0 1 2 4 1 14 32 54) :=
  copied test9 Fast.N9.check_2432_64 (by decide +kernel)

theorem check_2496_64 :
    Valid 9 Data9.centerNum 2496 64 (encode 9 0 0 1 1 2 10 36 57) :=
  copied test9 Fast.N9.check_2496_64 (by decide +kernel)

theorem check_2560_64 :
    Valid 9 Data9.centerNum 2560 64 (encode 9 2 1 4 9 13 25 81 129) :=
  copied test9 Fast.N9.check_2560_64 (by decide +kernel)

theorem check_2624_64 :
    Valid 9 Data9.centerNum 2624 64 (encode 9 0 0 1 9 14 41 87 161) :=
  copied test9 Fast.N9.check_2624_64 (by decide +kernel)

theorem check_2688_64 :
    Valid 9 Data9.centerNum 2688 64 (encode 9 0 1 0 1 4 24 41 74) :=
  copied test9 Fast.N9.check_2688_64 (by decide +kernel)

theorem check_2752_64 :
    Valid 9 Data9.centerNum 2752 64 (encode 9 0 0 1 4 9 16 38 82) :=
  copied test9 Fast.N9.check_2752_64 (by decide +kernel)

theorem check_2816_64 :
    Valid 9 Data9.centerNum 2816 64 (encode 9 2 3 6 12 25 49 101 210) :=
  copied test9 Fast.N9.check_2816_64 (by decide +kernel)

theorem check_2880_64 :
    Valid 9 Data9.centerNum 2880 64 (encode 9 3 3 3 7 40 67 133 244) :=
  copied test9 Fast.N9.check_2880_64 (by decide +kernel)

theorem check_2944_64 :
    Valid 9 Data9.centerNum 2944 64 (encode 9 1 0 2 4 12 21 60 122) :=
  copied test9 Fast.N9.check_2944_64 (by decide +kernel)

theorem check_3008_64 :
    Valid 9 Data9.centerNum 3008 64 (encode 9 1 0 2 4 18 39 77 147) :=
  copied test9 Fast.N9.check_3008_64 (by decide +kernel)

theorem check_3072_64 :
    Valid 9 Data9.centerNum 3072 64 (encode 9 0 0 0 0 0 3 15 38) :=
  copied test9 Fast.N9.check_3072_64 (by decide +kernel)

theorem check_3136_64 :
    Valid 9 Data9.centerNum 3136 64 (encode 9 0 0 0 2 3 8 20 55) :=
  copied test9 Fast.N9.check_3136_64 (by decide +kernel)

theorem check_3200_64 :
    Valid 9 Data9.centerNum 3200 64 (encode 9 0 0 0 0 1 3 5 17) :=
  copied test9 Fast.N9.check_3200_64 (by decide +kernel)

theorem check_3264_64 :
    Valid 9 Data9.centerNum 3264 64 (encode 9 0 0 0 0 1 1 9 19) :=
  copied test9 Fast.N9.check_3264_64 (by decide +kernel)

theorem check_3328_64 :
    Valid 9 Data9.centerNum 3328 64 (encode 9 0 0 0 1 3 7 26 71) :=
  copied test9 Fast.N9.check_3328_64 (by decide +kernel)

theorem check_3392_64 :
    Valid 9 Data9.centerNum 3392 64 (encode 9 0 0 0 3 7 29 56 99) :=
  copied test9 Fast.N9.check_3392_64 (by decide +kernel)

theorem check_3456_64 :
    Valid 9 Data9.centerNum 3456 64 (encode 9 0 0 0 0 0 2 6 27) :=
  copied test9 Fast.N9.check_3456_64 (by decide +kernel)

theorem check_3520_64 :
    Valid 9 Data9.centerNum 3520 64 (encode 9 0 0 0 0 4 9 33 64) :=
  copied test9 Fast.N9.check_3520_64 (by decide +kernel)

theorem check_3584_64 :
    Valid 9 Data9.centerNum 3584 64 (encode 9 0 0 0 2 7 12 33 58) :=
  copied test9 Fast.N9.check_3584_64 (by decide +kernel)

theorem check_3648_64 :
    Valid 9 Data9.centerNum 3648 64 (encode 9 1 0 2 3 5 18 34 83) :=
  copied test9 Fast.N9.check_3648_64 (by decide +kernel)

theorem check_3712_64 :
    Valid 9 Data9.centerNum 3712 64 (encode 9 0 0 0 1 4 4 12 27) :=
  copied test9 Fast.N9.check_3712_64 (by decide +kernel)

theorem check_3776_64 :
    Valid 9 Data9.centerNum 3776 64 (encode 9 0 0 0 1 3 2 19 40) :=
  copied test9 Fast.N9.check_3776_64 (by decide +kernel)

theorem check_3840_64 :
    Valid 9 Data9.centerNum 3840 64 (encode 9 0 1 1 7 16 29 57 132) :=
  copied test9 Fast.N9.check_3840_64 (by decide +kernel)

theorem check_3904_64 :
    Valid 9 Data9.centerNum 3904 64 (encode 9 1 0 2 9 14 35 85 152) :=
  copied test9 Fast.N9.check_3904_64 (by decide +kernel)

theorem check_3968_64 :
    Valid 9 Data9.centerNum 3968 64 (encode 9 0 0 0 3 6 18 25 58) :=
  copied test9 Fast.N9.check_3968_64 (by decide +kernel)

theorem check_4032_64 :
    Valid 9 Data9.centerNum 4032 64 (encode 9 0 1 1 3 6 15 31 78) :=
  copied test9 Fast.N9.check_4032_64 (by decide +kernel)

theorem check_0_128 :
    Valid 9 Data9.centerNum 0 128 (encode 9 0 0 1 6 15 38 86 157) :=
  joined check_0_64 check_64_64 (by decide) (by decide) (by decide +kernel)

theorem check_128_128 :
    Valid 9 Data9.centerNum 128 128 (encode 9 0 0 1 0 5 16 31 99) :=
  joined check_128_64 check_192_64 (by decide) (by decide) (by decide +kernel)

theorem check_256_128 :
    Valid 9 Data9.centerNum 256 128 (encode 9 0 0 6 19 32 78 159 291) :=
  joined check_256_64 check_320_64 (by decide) (by decide) (by decide +kernel)

theorem check_384_128 :
    Valid 9 Data9.centerNum 384 128 (encode 9 0 0 1 5 16 42 84 186) :=
  joined check_384_64 check_448_64 (by decide) (by decide) (by decide +kernel)

theorem check_512_128 :
    Valid 9 Data9.centerNum 512 128 (encode 9 3 0 3 13 23 67 138 272) :=
  joined check_512_64 check_576_64 (by decide) (by decide) (by decide +kernel)

theorem check_640_128 :
    Valid 9 Data9.centerNum 640 128 (encode 9 1 1 1 4 7 21 74 155) :=
  joined check_640_64 check_704_64 (by decide) (by decide) (by decide +kernel)

theorem check_768_128 :
    Valid 9 Data9.centerNum 768 128 (encode 9 4 7 7 35 56 122 229 461) :=
  joined check_768_64 check_832_64 (by decide) (by decide) (by decide +kernel)

theorem check_896_128 :
    Valid 9 Data9.centerNum 896 128 (encode 9 1 1 7 12 28 66 107 278) :=
  joined check_896_64 check_960_64 (by decide) (by decide) (by decide +kernel)

theorem check_0_256 :
    Valid 9 Data9.centerNum 0 256 (encode 9 0 0 2 6 20 54 117 256) :=
  joined check_0_128 check_128_128 (by decide) (by decide) (by decide +kernel)

theorem check_256_256 :
    Valid 9 Data9.centerNum 256 256 (encode 9 0 0 7 24 48 120 243 477) :=
  joined check_256_128 check_384_128 (by decide) (by decide) (by decide +kernel)

theorem check_512_256 :
    Valid 9 Data9.centerNum 512 256 (encode 9 4 1 4 17 30 88 212 427) :=
  joined check_512_128 check_640_128 (by decide) (by decide) (by decide +kernel)

theorem check_768_256 :
    Valid 9 Data9.centerNum 768 256 (encode 9 5 8 14 47 84 188 336 739) :=
  joined check_768_128 check_896_128 (by decide) (by decide) (by decide +kernel)

theorem check_0_512 :
    Valid 9 Data9.centerNum 0 512 (encode 9 0 0 9 30 68 174 360 733) :=
  joined check_0_256 check_256_256 (by decide) (by decide) (by decide +kernel)

theorem check_512_512 :
    Valid 9 Data9.centerNum 512 512 (encode 9 9 9 18 64 114 276 548 1166) :=
  joined check_512_256 check_768_256 (by decide) (by decide) (by decide +kernel)

theorem check_0_1024 :
    Valid 9 Data9.centerNum 0 1024 (encode 9 9 9 27 94 182 450 908 1899) :=
  joined check_0_512 check_512_512 (by decide) (by decide) (by decide +kernel)

theorem check_1024_128 :
    Valid 9 Data9.centerNum 1024 128 (encode 9 0 0 3 4 5 21 45 96) :=
  joined check_1024_64 check_1088_64 (by decide) (by decide) (by decide +kernel)

theorem check_1152_128 :
    Valid 9 Data9.centerNum 1152 128 (encode 9 0 0 0 1 5 6 16 60) :=
  joined check_1152_64 check_1216_64 (by decide) (by decide) (by decide +kernel)

theorem check_1280_128 :
    Valid 9 Data9.centerNum 1280 128 (encode 9 2 3 5 9 22 48 99 224) :=
  joined check_1280_64 check_1344_64 (by decide) (by decide) (by decide +kernel)

theorem check_1408_128 :
    Valid 9 Data9.centerNum 1408 128 (encode 9 2 0 1 2 8 25 52 123) :=
  joined check_1408_64 check_1472_64 (by decide) (by decide) (by decide +kernel)

theorem check_1536_128 :
    Valid 9 Data9.centerNum 1536 128 (encode 9 0 0 2 6 15 56 98 193) :=
  joined check_1536_64 check_1600_64 (by decide) (by decide) (by decide +kernel)

theorem check_1664_128 :
    Valid 9 Data9.centerNum 1664 128 (encode 9 0 0 0 3 9 24 41 99) :=
  joined check_1664_64 check_1728_64 (by decide) (by decide) (by decide +kernel)

theorem check_1792_128 :
    Valid 9 Data9.centerNum 1792 128 (encode 9 2 2 6 12 49 101 180 335) :=
  joined check_1792_64 check_1856_64 (by decide) (by decide) (by decide +kernel)

theorem check_1920_128 :
    Valid 9 Data9.centerNum 1920 128 (encode 9 0 0 2 8 26 48 111 196) :=
  joined check_1920_64 check_1984_64 (by decide) (by decide) (by decide +kernel)

theorem check_1024_256 :
    Valid 9 Data9.centerNum 1024 256 (encode 9 0 0 3 5 10 27 61 156) :=
  joined check_1024_128 check_1152_128 (by decide) (by decide) (by decide +kernel)

theorem check_1280_256 :
    Valid 9 Data9.centerNum 1280 256 (encode 9 4 3 6 11 30 73 151 347) :=
  joined check_1280_128 check_1408_128 (by decide) (by decide) (by decide +kernel)

theorem check_1536_256 :
    Valid 9 Data9.centerNum 1536 256 (encode 9 0 0 2 9 24 80 139 292) :=
  joined check_1536_128 check_1664_128 (by decide) (by decide) (by decide +kernel)

theorem check_1792_256 :
    Valid 9 Data9.centerNum 1792 256 (encode 9 2 2 8 20 75 149 291 531) :=
  joined check_1792_128 check_1920_128 (by decide) (by decide) (by decide +kernel)

theorem check_1024_512 :
    Valid 9 Data9.centerNum 1024 512 (encode 9 4 3 9 16 40 100 212 503) :=
  joined check_1024_256 check_1280_256 (by decide) (by decide) (by decide +kernel)

theorem check_1536_512 :
    Valid 9 Data9.centerNum 1536 512 (encode 9 2 2 10 29 99 229 430 823) :=
  joined check_1536_256 check_1792_256 (by decide) (by decide) (by decide +kernel)

theorem check_1024_1024 :
    Valid 9 Data9.centerNum 1024 1024 (encode 9 6 5 19 45 139 329 642 1326) :=
  joined check_1024_512 check_1536_512 (by decide) (by decide) (by decide +kernel)

theorem check_2048_128 :
    Valid 9 Data9.centerNum 2048 128 (encode 9 0 1 2 5 13 29 63 127) :=
  joined check_2048_64 check_2112_64 (by decide) (by decide) (by decide +kernel)

theorem check_2176_128 :
    Valid 9 Data9.centerNum 2176 128 (encode 9 0 0 1 1 6 8 22 68) :=
  joined check_2176_64 check_2240_64 (by decide) (by decide) (by decide +kernel)

theorem check_2304_128 :
    Valid 9 Data9.centerNum 2304 128 (encode 9 1 1 4 8 36 60 129 249) :=
  joined check_2304_64 check_2368_64 (by decide) (by decide) (by decide +kernel)

theorem check_2432_128 :
    Valid 9 Data9.centerNum 2432 128 (encode 9 0 1 3 5 3 24 68 111) :=
  joined check_2432_64 check_2496_64 (by decide) (by decide) (by decide +kernel)

theorem check_2560_128 :
    Valid 9 Data9.centerNum 2560 128 (encode 9 2 1 5 18 27 66 168 290) :=
  joined check_2560_64 check_2624_64 (by decide) (by decide) (by decide +kernel)

theorem check_2688_128 :
    Valid 9 Data9.centerNum 2688 128 (encode 9 0 1 1 5 13 40 79 156) :=
  joined check_2688_64 check_2752_64 (by decide) (by decide) (by decide +kernel)

theorem check_2816_128 :
    Valid 9 Data9.centerNum 2816 128 (encode 9 5 6 9 19 65 116 234 454) :=
  joined check_2816_64 check_2880_64 (by decide) (by decide) (by decide +kernel)

theorem check_2944_128 :
    Valid 9 Data9.centerNum 2944 128 (encode 9 2 0 4 8 30 60 137 269) :=
  joined check_2944_64 check_3008_64 (by decide) (by decide) (by decide +kernel)

theorem check_2048_256 :
    Valid 9 Data9.centerNum 2048 256 (encode 9 0 1 3 6 19 37 85 195) :=
  joined check_2048_128 check_2176_128 (by decide) (by decide) (by decide +kernel)

theorem check_2304_256 :
    Valid 9 Data9.centerNum 2304 256 (encode 9 1 2 7 13 39 84 197 360) :=
  joined check_2304_128 check_2432_128 (by decide) (by decide) (by decide +kernel)

theorem check_2560_256 :
    Valid 9 Data9.centerNum 2560 256 (encode 9 2 2 6 23 40 106 247 446) :=
  joined check_2560_128 check_2688_128 (by decide) (by decide) (by decide +kernel)

theorem check_2816_256 :
    Valid 9 Data9.centerNum 2816 256 (encode 9 7 6 13 27 95 176 371 723) :=
  joined check_2816_128 check_2944_128 (by decide) (by decide) (by decide +kernel)

theorem check_2048_512 :
    Valid 9 Data9.centerNum 2048 512 (encode 9 1 3 10 19 58 121 282 555) :=
  joined check_2048_256 check_2304_256 (by decide) (by decide) (by decide +kernel)

theorem check_2560_512 :
    Valid 9 Data9.centerNum 2560 512 (encode 9 9 8 19 50 135 282 618 1169) :=
  joined check_2560_256 check_2816_256 (by decide) (by decide) (by decide +kernel)

theorem check_2048_1024 :
    Valid 9 Data9.centerNum 2048 1024 (encode 9 10 11 29 69 193 403 900 1724) :=
  joined check_2048_512 check_2560_512 (by decide) (by decide) (by decide +kernel)

theorem check_3072_128 :
    Valid 9 Data9.centerNum 3072 128 (encode 9 0 0 0 2 3 11 35 93) :=
  joined check_3072_64 check_3136_64 (by decide) (by decide) (by decide +kernel)

theorem check_3200_128 :
    Valid 9 Data9.centerNum 3200 128 (encode 9 0 0 0 0 2 4 14 36) :=
  joined check_3200_64 check_3264_64 (by decide) (by decide) (by decide +kernel)

theorem check_3328_128 :
    Valid 9 Data9.centerNum 3328 128 (encode 9 0 0 0 4 10 36 82 170) :=
  joined check_3328_64 check_3392_64 (by decide) (by decide) (by decide +kernel)

theorem check_3456_128 :
    Valid 9 Data9.centerNum 3456 128 (encode 9 0 0 0 0 4 11 39 91) :=
  joined check_3456_64 check_3520_64 (by decide) (by decide) (by decide +kernel)

theorem check_3584_128 :
    Valid 9 Data9.centerNum 3584 128 (encode 9 1 0 2 5 12 30 67 141) :=
  joined check_3584_64 check_3648_64 (by decide) (by decide) (by decide +kernel)

theorem check_3712_128 :
    Valid 9 Data9.centerNum 3712 128 (encode 9 0 0 0 2 7 6 31 67) :=
  joined check_3712_64 check_3776_64 (by decide) (by decide) (by decide +kernel)

theorem check_3840_128 :
    Valid 9 Data9.centerNum 3840 128 (encode 9 1 1 3 16 30 64 142 284) :=
  joined check_3840_64 check_3904_64 (by decide) (by decide) (by decide +kernel)

theorem check_3968_128 :
    Valid 9 Data9.centerNum 3968 128 (encode 9 0 1 1 6 12 33 56 136) :=
  joined check_3968_64 check_4032_64 (by decide) (by decide) (by decide +kernel)

theorem check_3072_256 :
    Valid 9 Data9.centerNum 3072 256 (encode 9 0 0 0 2 5 15 49 129) :=
  joined check_3072_128 check_3200_128 (by decide) (by decide) (by decide +kernel)

theorem check_3328_256 :
    Valid 9 Data9.centerNum 3328 256 (encode 9 0 0 0 4 14 47 121 261) :=
  joined check_3328_128 check_3456_128 (by decide) (by decide) (by decide +kernel)

theorem check_3584_256 :
    Valid 9 Data9.centerNum 3584 256 (encode 9 1 0 2 7 19 36 98 208) :=
  joined check_3584_128 check_3712_128 (by decide) (by decide) (by decide +kernel)

theorem check_3840_256 :
    Valid 9 Data9.centerNum 3840 256 (encode 9 1 2 4 22 42 97 198 420) :=
  joined check_3840_128 check_3968_128 (by decide) (by decide) (by decide +kernel)

theorem check_3072_512 :
    Valid 9 Data9.centerNum 3072 512 (encode 9 0 0 0 6 19 62 170 390) :=
  joined check_3072_256 check_3328_256 (by decide) (by decide) (by decide +kernel)

theorem check_3584_512 :
    Valid 9 Data9.centerNum 3584 512 (encode 9 2 2 6 29 61 133 296 628) :=
  joined check_3584_256 check_3840_256 (by decide) (by decide) (by decide +kernel)

theorem check_3072_1024 :
    Valid 9 Data9.centerNum 3072 1024 (encode 9 2 2 6 35 80 195 466 1018) :=
  joined check_3072_512 check_3584_512 (by decide) (by decide) (by decide +kernel)

theorem check_0_2048 :
    Valid 9 Data9.centerNum 0 2048 (encode 9 15 14 46 139 321 779 1550 3225) :=
  joined check_0_1024 check_1024_1024 (by decide) (by decide) (by decide +kernel)

theorem check_2048_2048 :
    Valid 9 Data9.centerNum 2048 2048 (encode 9 12 13 35 104 273 598 1366 2742) :=
  joined check_2048_1024 check_3072_1024 (by decide) (by decide) (by decide +kernel)

theorem check_0_4096 :
    Valid 9 Data9.centerNum 0 4096 (encode 9 27 27 81 243 594 1377 2916 5967) :=
  joined check_0_2048 check_2048_2048 (by decide) (by decide) (by decide +kernel)

end N9

end
end Leech24.Counting
