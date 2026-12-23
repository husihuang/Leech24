import Leech24.FastIdentities
import Leech24.ShellCert7_0
import Leech24.ShellCert7_1
import Leech24.ShellCert7_2
import Leech24.ShellCert7_3

/-!
# All information words at the center of cycle length 7
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

namespace N7

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 400000

theorem check_0_64 :
    Valid 7 Data7.centerNum 0 64 (encode 7 0 0 0 2 2 12 50 112) :=
  copied test7 Fast.N7.check_0_64 (by decide +kernel)

theorem check_64_64 :
    Valid 7 Data7.centerNum 64 64 (encode 7 0 0 2 6 9 33 98 235) :=
  copied test7 Fast.N7.check_64_64 (by decide +kernel)

theorem check_128_64 :
    Valid 7 Data7.centerNum 128 64 (encode 7 0 0 1 3 11 44 86 235) :=
  copied test7 Fast.N7.check_128_64 (by decide +kernel)

theorem check_192_64 :
    Valid 7 Data7.centerNum 192 64 (encode 7 0 0 1 8 33 81 190 417) :=
  copied test7 Fast.N7.check_192_64 (by decide +kernel)

theorem check_256_64 :
    Valid 7 Data7.centerNum 256 64 (encode 7 0 0 0 1 4 15 47 98) :=
  copied test7 Fast.N7.check_256_64 (by decide +kernel)

theorem check_320_64 :
    Valid 7 Data7.centerNum 320 64 (encode 7 0 0 0 1 10 21 74 176) :=
  copied test7 Fast.N7.check_320_64 (by decide +kernel)

theorem check_384_64 :
    Valid 7 Data7.centerNum 384 64 (encode 7 0 0 1 1 7 27 69 181) :=
  copied test7 Fast.N7.check_384_64 (by decide +kernel)

theorem check_448_64 :
    Valid 7 Data7.centerNum 448 64 (encode 7 0 0 0 3 15 39 125 298) :=
  copied test7 Fast.N7.check_448_64 (by decide +kernel)

theorem check_512_64 :
    Valid 7 Data7.centerNum 512 64 (encode 7 0 1 2 4 20 37 119 258) :=
  copied test7 Fast.N7.check_512_64 (by decide +kernel)

theorem check_576_64 :
    Valid 7 Data7.centerNum 576 64 (encode 7 0 1 1 11 24 82 184 405) :=
  copied test7 Fast.N7.check_576_64 (by decide +kernel)

theorem check_640_64 :
    Valid 7 Data7.centerNum 640 64 (encode 7 0 0 4 8 33 65 187 417) :=
  copied test7 Fast.N7.check_640_64 (by decide +kernel)

theorem check_704_64 :
    Valid 7 Data7.centerNum 704 64 (encode 7 0 0 5 16 52 143 300 625) :=
  copied test7 Fast.N7.check_704_64 (by decide +kernel)

theorem check_768_64 :
    Valid 7 Data7.centerNum 768 64 (encode 7 0 0 0 8 17 33 90 216) :=
  copied test7 Fast.N7.check_768_64 (by decide +kernel)

theorem check_832_64 :
    Valid 7 Data7.centerNum 832 64 (encode 7 0 0 2 6 22 61 150 334) :=
  copied test7 Fast.N7.check_832_64 (by decide +kernel)

theorem check_896_64 :
    Valid 7 Data7.centerNum 896 64 (encode 7 0 0 1 10 20 62 144 331) :=
  copied test7 Fast.N7.check_896_64 (by decide +kernel)

theorem check_960_64 :
    Valid 7 Data7.centerNum 960 64 (encode 7 3 1 6 14 32 91 224 459) :=
  copied test7 Fast.N7.check_960_64 (by decide +kernel)

theorem check_1024_64 :
    Valid 7 Data7.centerNum 1024 64 (encode 7 0 0 0 1 7 25 62 177) :=
  copied test7 Fast.N7.check_1024_64 (by decide +kernel)

theorem check_1088_64 :
    Valid 7 Data7.centerNum 1088 64 (encode 7 0 0 0 6 22 52 138 318) :=
  copied test7 Fast.N7.check_1088_64 (by decide +kernel)

theorem check_1152_64 :
    Valid 7 Data7.centerNum 1152 64 (encode 7 0 0 0 9 15 58 133 324) :=
  copied test7 Fast.N7.check_1152_64 (by decide +kernel)

theorem check_1216_64 :
    Valid 7 Data7.centerNum 1216 64 (encode 7 0 2 5 14 49 116 250 526) :=
  copied test7 Fast.N7.check_1216_64 (by decide +kernel)

theorem check_1280_64 :
    Valid 7 Data7.centerNum 1280 64 (encode 7 0 0 1 2 4 5 31 90) :=
  copied test7 Fast.N7.check_1280_64 (by decide +kernel)

theorem check_1344_64 :
    Valid 7 Data7.centerNum 1344 64 (encode 7 0 0 0 2 7 23 73 191) :=
  copied test7 Fast.N7.check_1344_64 (by decide +kernel)

theorem check_1408_64 :
    Valid 7 Data7.centerNum 1408 64 (encode 7 0 0 0 2 9 20 74 192) :=
  copied test7 Fast.N7.check_1408_64 (by decide +kernel)

theorem check_1472_64 :
    Valid 7 Data7.centerNum 1472 64 (encode 7 0 0 0 6 24 66 159 368) :=
  copied test7 Fast.N7.check_1472_64 (by decide +kernel)

theorem check_1536_64 :
    Valid 7 Data7.centerNum 1536 64 (encode 7 0 0 1 1 17 40 110 272) :=
  copied test7 Fast.N7.check_1536_64 (by decide +kernel)

theorem check_1600_64 :
    Valid 7 Data7.centerNum 1600 64 (encode 7 0 1 1 12 35 89 214 469) :=
  copied test7 Fast.N7.check_1600_64 (by decide +kernel)

theorem check_1664_64 :
    Valid 7 Data7.centerNum 1664 64 (encode 7 0 2 2 8 33 95 215 465) :=
  copied test7 Fast.N7.check_1664_64 (by decide +kernel)

theorem check_1728_64 :
    Valid 7 Data7.centerNum 1728 64 (encode 7 1 1 12 31 69 162 351 744) :=
  copied test7 Fast.N7.check_1728_64 (by decide +kernel)

theorem check_1792_64 :
    Valid 7 Data7.centerNum 1792 64 (encode 7 0 0 0 4 8 33 75 190) :=
  copied test7 Fast.N7.check_1792_64 (by decide +kernel)

theorem check_1856_64 :
    Valid 7 Data7.centerNum 1856 64 (encode 7 0 0 2 11 19 50 134 344) :=
  copied test7 Fast.N7.check_1856_64 (by decide +kernel)

theorem check_1920_64 :
    Valid 7 Data7.centerNum 1920 64 (encode 7 0 0 2 5 19 62 144 331) :=
  copied test7 Fast.N7.check_1920_64 (by decide +kernel)

theorem check_1984_64 :
    Valid 7 Data7.centerNum 1984 64 (encode 7 0 0 0 14 34 101 246 552) :=
  copied test7 Fast.N7.check_1984_64 (by decide +kernel)

theorem check_2048_64 :
    Valid 7 Data7.centerNum 2048 64 (encode 7 0 0 2 3 11 31 113 273) :=
  copied test7 Fast.N7.check_2048_64 (by decide +kernel)

theorem check_2112_64 :
    Valid 7 Data7.centerNum 2112 64 (encode 7 0 0 2 8 20 71 178 452) :=
  copied test7 Fast.N7.check_2112_64 (by decide +kernel)

theorem check_2176_64 :
    Valid 7 Data7.centerNum 2176 64 (encode 7 0 1 3 7 20 58 195 455) :=
  copied test7 Fast.N7.check_2176_64 (by decide +kernel)

theorem check_2240_64 :
    Valid 7 Data7.centerNum 2240 64 (encode 7 1 1 4 21 57 145 318 686) :=
  copied test7 Fast.N7.check_2240_64 (by decide +kernel)

theorem check_2304_64 :
    Valid 7 Data7.centerNum 2304 64 (encode 7 0 0 0 1 7 18 62 171) :=
  copied test7 Fast.N7.check_2304_64 (by decide +kernel)

theorem check_2368_64 :
    Valid 7 Data7.centerNum 2368 64 (encode 7 0 1 2 4 17 39 121 286) :=
  copied test7 Fast.N7.check_2368_64 (by decide +kernel)

theorem check_2432_64 :
    Valid 7 Data7.centerNum 2432 64 (encode 7 0 0 3 5 14 42 113 297) :=
  copied test7 Fast.N7.check_2432_64 (by decide +kernel)

theorem check_2496_64 :
    Valid 7 Data7.centerNum 2496 64 (encode 7 0 0 3 12 33 92 214 470) :=
  copied test7 Fast.N7.check_2496_64 (by decide +kernel)

theorem check_2560_64 :
    Valid 7 Data7.centerNum 2560 64 (encode 7 0 0 1 6 22 72 184 435) :=
  copied test7 Fast.N7.check_2560_64 (by decide +kernel)

theorem check_2624_64 :
    Valid 7 Data7.centerNum 2624 64 (encode 7 2 1 5 18 52 117 310 659) :=
  copied test7 Fast.N7.check_2624_64 (by decide +kernel)

theorem check_2688_64 :
    Valid 7 Data7.centerNum 2688 64 (encode 7 2 0 8 15 48 131 300 654) :=
  copied test7 Fast.N7.check_2688_64 (by decide +kernel)

theorem check_2752_64 :
    Valid 7 Data7.centerNum 2752 64 (encode 7 2 5 14 33 96 202 469 966) :=
  copied test7 Fast.N7.check_2752_64 (by decide +kernel)

theorem check_2816_64 :
    Valid 7 Data7.centerNum 2816 64 (encode 7 0 3 4 9 20 57 131 335) :=
  copied test7 Fast.N7.check_2816_64 (by decide +kernel)

theorem check_2880_64 :
    Valid 7 Data7.centerNum 2880 64 (encode 7 0 1 2 18 38 96 215 482) :=
  copied test7 Fast.N7.check_2880_64 (by decide +kernel)

theorem check_2944_64 :
    Valid 7 Data7.centerNum 2944 64 (encode 7 0 0 5 15 37 99 212 492) :=
  copied test7 Fast.N7.check_2944_64 (by decide +kernel)

theorem check_3008_64 :
    Valid 7 Data7.centerNum 3008 64 (encode 7 0 3 6 23 67 161 334 724) :=
  copied test7 Fast.N7.check_3008_64 (by decide +kernel)

theorem check_3072_64 :
    Valid 7 Data7.centerNum 3072 64 (encode 7 0 0 1 4 15 55 144 346) :=
  copied test7 Fast.N7.check_3072_64 (by decide +kernel)

theorem check_3136_64 :
    Valid 7 Data7.centerNum 3136 64 (encode 7 1 2 2 16 40 111 279 584) :=
  copied test7 Fast.N7.check_3136_64 (by decide +kernel)

theorem check_3200_64 :
    Valid 7 Data7.centerNum 3200 64 (encode 7 1 1 4 14 40 117 275 577) :=
  copied test7 Fast.N7.check_3200_64 (by decide +kernel)

theorem check_3264_64 :
    Valid 7 Data7.centerNum 3264 64 (encode 7 4 5 12 34 79 215 450 855) :=
  copied test7 Fast.N7.check_3264_64 (by decide +kernel)

theorem check_3328_64 :
    Valid 7 Data7.centerNum 3328 64 (encode 7 0 0 0 2 4 29 77 200) :=
  copied test7 Fast.N7.check_3328_64 (by decide +kernel)

theorem check_3392_64 :
    Valid 7 Data7.centerNum 3392 64 (encode 7 0 0 2 6 17 56 147 367) :=
  copied test7 Fast.N7.check_3392_64 (by decide +kernel)

theorem check_3456_64 :
    Valid 7 Data7.centerNum 3456 64 (encode 7 0 0 2 4 22 52 151 359) :=
  copied test7 Fast.N7.check_3456_64 (by decide +kernel)

theorem check_3520_64 :
    Valid 7 Data7.centerNum 3520 64 (encode 7 1 0 3 18 44 119 270 572) :=
  copied test7 Fast.N7.check_3520_64 (by decide +kernel)

theorem check_3584_64 :
    Valid 7 Data7.centerNum 3584 64 (encode 7 2 0 1 9 32 92 226 502) :=
  copied test7 Fast.N7.check_3584_64 (by decide +kernel)

theorem check_3648_64 :
    Valid 7 Data7.centerNum 3648 64 (encode 7 1 2 10 16 72 160 374 781) :=
  copied test7 Fast.N7.check_3648_64 (by decide +kernel)

theorem check_3712_64 :
    Valid 7 Data7.centerNum 3712 64 (encode 7 0 4 5 28 62 158 377 797) :=
  copied test7 Fast.N7.check_3712_64 (by decide +kernel)

theorem check_3776_64 :
    Valid 7 Data7.centerNum 3776 64 (encode 7 5 5 19 46 127 276 573 1087) :=
  copied test7 Fast.N7.check_3776_64 (by decide +kernel)

theorem check_3840_64 :
    Valid 7 Data7.centerNum 3840 64 (encode 7 0 0 1 3 18 51 129 350) :=
  copied test7 Fast.N7.check_3840_64 (by decide +kernel)

theorem check_3904_64 :
    Valid 7 Data7.centerNum 3904 64 (encode 7 0 2 3 13 34 103 241 542) :=
  copied test7 Fast.N7.check_3904_64 (by decide +kernel)

theorem check_3968_64 :
    Valid 7 Data7.centerNum 3968 64 (encode 7 1 1 3 12 40 98 231 540) :=
  copied test7 Fast.N7.check_3968_64 (by decide +kernel)

theorem check_4032_64 :
    Valid 7 Data7.centerNum 4032 64 (encode 7 1 2 12 33 73 179 389 808) :=
  copied test7 Fast.N7.check_4032_64 (by decide +kernel)

theorem check_0_128 :
    Valid 7 Data7.centerNum 0 128 (encode 7 0 0 2 8 11 45 148 347) :=
  joined check_0_64 check_64_64 (by decide) (by decide) (by decide +kernel)

theorem check_128_128 :
    Valid 7 Data7.centerNum 128 128 (encode 7 0 0 2 11 44 125 276 652) :=
  joined check_128_64 check_192_64 (by decide) (by decide) (by decide +kernel)

theorem check_256_128 :
    Valid 7 Data7.centerNum 256 128 (encode 7 0 0 0 2 14 36 121 274) :=
  joined check_256_64 check_320_64 (by decide) (by decide) (by decide +kernel)

theorem check_384_128 :
    Valid 7 Data7.centerNum 384 128 (encode 7 0 0 1 4 22 66 194 479) :=
  joined check_384_64 check_448_64 (by decide) (by decide) (by decide +kernel)

theorem check_512_128 :
    Valid 7 Data7.centerNum 512 128 (encode 7 0 2 3 15 44 119 303 663) :=
  joined check_512_64 check_576_64 (by decide) (by decide) (by decide +kernel)

theorem check_640_128 :
    Valid 7 Data7.centerNum 640 128 (encode 7 0 0 9 24 85 208 487 1042) :=
  joined check_640_64 check_704_64 (by decide) (by decide) (by decide +kernel)

theorem check_768_128 :
    Valid 7 Data7.centerNum 768 128 (encode 7 0 0 2 14 39 94 240 550) :=
  joined check_768_64 check_832_64 (by decide) (by decide) (by decide +kernel)

theorem check_896_128 :
    Valid 7 Data7.centerNum 896 128 (encode 7 3 1 7 24 52 153 368 790) :=
  joined check_896_64 check_960_64 (by decide) (by decide) (by decide +kernel)

theorem check_0_256 :
    Valid 7 Data7.centerNum 0 256 (encode 7 0 0 4 19 55 170 424 999) :=
  joined check_0_128 check_128_128 (by decide) (by decide) (by decide +kernel)

theorem check_256_256 :
    Valid 7 Data7.centerNum 256 256 (encode 7 0 0 1 6 36 102 315 753) :=
  joined check_256_128 check_384_128 (by decide) (by decide) (by decide +kernel)

theorem check_512_256 :
    Valid 7 Data7.centerNum 512 256 (encode 7 0 2 12 39 129 327 790 1705) :=
  joined check_512_128 check_640_128 (by decide) (by decide) (by decide +kernel)

theorem check_768_256 :
    Valid 7 Data7.centerNum 768 256 (encode 7 3 1 9 38 91 247 608 1340) :=
  joined check_768_128 check_896_128 (by decide) (by decide) (by decide +kernel)

theorem check_0_512 :
    Valid 7 Data7.centerNum 0 512 (encode 7 0 0 5 25 91 272 739 1752) :=
  joined check_0_256 check_256_256 (by decide) (by decide) (by decide +kernel)

theorem check_512_512 :
    Valid 7 Data7.centerNum 512 512 (encode 7 3 3 21 77 220 574 1398 3045) :=
  joined check_512_256 check_768_256 (by decide) (by decide) (by decide +kernel)

theorem check_0_1024 :
    Valid 7 Data7.centerNum 0 1024 (encode 7 3 3 26 102 311 846 2137 4797) :=
  joined check_0_512 check_512_512 (by decide) (by decide) (by decide +kernel)

theorem check_1024_128 :
    Valid 7 Data7.centerNum 1024 128 (encode 7 0 0 0 7 29 77 200 495) :=
  joined check_1024_64 check_1088_64 (by decide) (by decide) (by decide +kernel)

theorem check_1152_128 :
    Valid 7 Data7.centerNum 1152 128 (encode 7 0 2 5 23 64 174 383 850) :=
  joined check_1152_64 check_1216_64 (by decide) (by decide) (by decide +kernel)

theorem check_1280_128 :
    Valid 7 Data7.centerNum 1280 128 (encode 7 0 0 1 4 11 28 104 281) :=
  joined check_1280_64 check_1344_64 (by decide) (by decide) (by decide +kernel)

theorem check_1408_128 :
    Valid 7 Data7.centerNum 1408 128 (encode 7 0 0 0 8 33 86 233 560) :=
  joined check_1408_64 check_1472_64 (by decide) (by decide) (by decide +kernel)

theorem check_1536_128 :
    Valid 7 Data7.centerNum 1536 128 (encode 7 0 1 2 13 52 129 324 741) :=
  joined check_1536_64 check_1600_64 (by decide) (by decide) (by decide +kernel)

theorem check_1664_128 :
    Valid 7 Data7.centerNum 1664 128 (encode 7 1 3 14 39 102 257 566 1209) :=
  joined check_1664_64 check_1728_64 (by decide) (by decide) (by decide +kernel)

theorem check_1792_128 :
    Valid 7 Data7.centerNum 1792 128 (encode 7 0 0 2 15 27 83 209 534) :=
  joined check_1792_64 check_1856_64 (by decide) (by decide) (by decide +kernel)

theorem check_1920_128 :
    Valid 7 Data7.centerNum 1920 128 (encode 7 0 0 2 19 53 163 390 883) :=
  joined check_1920_64 check_1984_64 (by decide) (by decide) (by decide +kernel)

theorem check_1024_256 :
    Valid 7 Data7.centerNum 1024 256 (encode 7 0 2 5 30 93 251 583 1345) :=
  joined check_1024_128 check_1152_128 (by decide) (by decide) (by decide +kernel)

theorem check_1280_256 :
    Valid 7 Data7.centerNum 1280 256 (encode 7 0 0 1 12 44 114 337 841) :=
  joined check_1280_128 check_1408_128 (by decide) (by decide) (by decide +kernel)

theorem check_1536_256 :
    Valid 7 Data7.centerNum 1536 256 (encode 7 1 4 16 52 154 386 890 1950) :=
  joined check_1536_128 check_1664_128 (by decide) (by decide) (by decide +kernel)

theorem check_1792_256 :
    Valid 7 Data7.centerNum 1792 256 (encode 7 0 0 4 34 80 246 599 1417) :=
  joined check_1792_128 check_1920_128 (by decide) (by decide) (by decide +kernel)

theorem check_1024_512 :
    Valid 7 Data7.centerNum 1024 512 (encode 7 0 2 6 42 137 365 920 2186) :=
  joined check_1024_256 check_1280_256 (by decide) (by decide) (by decide +kernel)

theorem check_1536_512 :
    Valid 7 Data7.centerNum 1536 512 (encode 7 1 4 20 86 234 632 1489 3367) :=
  joined check_1536_256 check_1792_256 (by decide) (by decide) (by decide +kernel)

theorem check_1024_1024 :
    Valid 7 Data7.centerNum 1024 1024 (encode 7 1 6 26 128 371 997 2409 5553) :=
  joined check_1024_512 check_1536_512 (by decide) (by decide) (by decide +kernel)

theorem check_2048_128 :
    Valid 7 Data7.centerNum 2048 128 (encode 7 0 0 4 11 31 102 291 725) :=
  joined check_2048_64 check_2112_64 (by decide) (by decide) (by decide +kernel)

theorem check_2176_128 :
    Valid 7 Data7.centerNum 2176 128 (encode 7 1 2 7 28 77 203 513 1141) :=
  joined check_2176_64 check_2240_64 (by decide) (by decide) (by decide +kernel)

theorem check_2304_128 :
    Valid 7 Data7.centerNum 2304 128 (encode 7 0 1 2 5 24 57 183 457) :=
  joined check_2304_64 check_2368_64 (by decide) (by decide) (by decide +kernel)

theorem check_2432_128 :
    Valid 7 Data7.centerNum 2432 128 (encode 7 0 0 6 17 47 134 327 767) :=
  joined check_2432_64 check_2496_64 (by decide) (by decide) (by decide +kernel)

theorem check_2560_128 :
    Valid 7 Data7.centerNum 2560 128 (encode 7 2 1 6 24 74 189 494 1094) :=
  joined check_2560_64 check_2624_64 (by decide) (by decide) (by decide +kernel)

theorem check_2688_128 :
    Valid 7 Data7.centerNum 2688 128 (encode 7 4 5 22 48 144 333 769 1620) :=
  joined check_2688_64 check_2752_64 (by decide) (by decide) (by decide +kernel)

theorem check_2816_128 :
    Valid 7 Data7.centerNum 2816 128 (encode 7 0 4 6 27 58 153 346 817) :=
  joined check_2816_64 check_2880_64 (by decide) (by decide) (by decide +kernel)

theorem check_2944_128 :
    Valid 7 Data7.centerNum 2944 128 (encode 7 0 3 11 38 104 260 546 1216) :=
  joined check_2944_64 check_3008_64 (by decide) (by decide) (by decide +kernel)

theorem check_2048_256 :
    Valid 7 Data7.centerNum 2048 256 (encode 7 1 2 11 39 108 305 804 1866) :=
  joined check_2048_128 check_2176_128 (by decide) (by decide) (by decide +kernel)

theorem check_2304_256 :
    Valid 7 Data7.centerNum 2304 256 (encode 7 0 1 8 22 71 191 510 1224) :=
  joined check_2304_128 check_2432_128 (by decide) (by decide) (by decide +kernel)

theorem check_2560_256 :
    Valid 7 Data7.centerNum 2560 256 (encode 7 6 6 28 72 218 522 1263 2714) :=
  joined check_2560_128 check_2688_128 (by decide) (by decide) (by decide +kernel)

theorem check_2816_256 :
    Valid 7 Data7.centerNum 2816 256 (encode 7 0 7 17 65 162 413 892 2033) :=
  joined check_2816_128 check_2944_128 (by decide) (by decide) (by decide +kernel)

theorem check_2048_512 :
    Valid 7 Data7.centerNum 2048 512 (encode 7 1 3 19 61 179 496 1314 3090) :=
  joined check_2048_256 check_2304_256 (by decide) (by decide) (by decide +kernel)

theorem check_2560_512 :
    Valid 7 Data7.centerNum 2560 512 (encode 7 6 13 45 137 380 935 2155 4747) :=
  joined check_2560_256 check_2816_256 (by decide) (by decide) (by decide +kernel)

theorem check_2048_1024 :
    Valid 7 Data7.centerNum 2048 1024 (encode 7 7 16 64 198 559 1431 3469 7837) :=
  joined check_2048_512 check_2560_512 (by decide) (by decide) (by decide +kernel)

theorem check_3072_128 :
    Valid 7 Data7.centerNum 3072 128 (encode 7 1 2 3 20 55 166 423 930) :=
  joined check_3072_64 check_3136_64 (by decide) (by decide) (by decide +kernel)

theorem check_3200_128 :
    Valid 7 Data7.centerNum 3200 128 (encode 7 5 6 16 48 119 332 725 1432) :=
  joined check_3200_64 check_3264_64 (by decide) (by decide) (by decide +kernel)

theorem check_3328_128 :
    Valid 7 Data7.centerNum 3328 128 (encode 7 0 0 2 8 21 85 224 567) :=
  joined check_3328_64 check_3392_64 (by decide) (by decide) (by decide +kernel)

theorem check_3456_128 :
    Valid 7 Data7.centerNum 3456 128 (encode 7 1 0 5 22 66 171 421 931) :=
  joined check_3456_64 check_3520_64 (by decide) (by decide) (by decide +kernel)

theorem check_3584_128 :
    Valid 7 Data7.centerNum 3584 128 (encode 7 3 2 11 25 104 252 600 1283) :=
  joined check_3584_64 check_3648_64 (by decide) (by decide) (by decide +kernel)

theorem check_3712_128 :
    Valid 7 Data7.centerNum 3712 128 (encode 7 5 9 24 74 189 434 950 1884) :=
  joined check_3712_64 check_3776_64 (by decide) (by decide) (by decide +kernel)

theorem check_3840_128 :
    Valid 7 Data7.centerNum 3840 128 (encode 7 0 2 4 16 52 154 370 892) :=
  joined check_3840_64 check_3904_64 (by decide) (by decide) (by decide +kernel)

theorem check_3968_128 :
    Valid 7 Data7.centerNum 3968 128 (encode 7 2 3 15 45 113 277 620 1348) :=
  joined check_3968_64 check_4032_64 (by decide) (by decide) (by decide +kernel)

theorem check_3072_256 :
    Valid 7 Data7.centerNum 3072 256 (encode 7 6 8 19 68 174 498 1148 2362) :=
  joined check_3072_128 check_3200_128 (by decide) (by decide) (by decide +kernel)

theorem check_3328_256 :
    Valid 7 Data7.centerNum 3328 256 (encode 7 1 0 7 30 87 256 645 1498) :=
  joined check_3328_128 check_3456_128 (by decide) (by decide) (by decide +kernel)

theorem check_3584_256 :
    Valid 7 Data7.centerNum 3584 256 (encode 7 8 11 35 99 293 686 1550 3167) :=
  joined check_3584_128 check_3712_128 (by decide) (by decide) (by decide +kernel)

theorem check_3840_256 :
    Valid 7 Data7.centerNum 3840 256 (encode 7 2 5 19 61 165 431 990 2240) :=
  joined check_3840_128 check_3968_128 (by decide) (by decide) (by decide +kernel)

theorem check_3072_512 :
    Valid 7 Data7.centerNum 3072 512 (encode 7 7 8 26 98 261 754 1793 3860) :=
  joined check_3072_256 check_3328_256 (by decide) (by decide) (by decide +kernel)

theorem check_3584_512 :
    Valid 7 Data7.centerNum 3584 512 (encode 7 10 16 54 160 458 1117 2540 5407) :=
  joined check_3584_256 check_3840_256 (by decide) (by decide) (by decide +kernel)

theorem check_3072_1024 :
    Valid 7 Data7.centerNum 3072 1024 (encode 7 17 24 80 258 719 1871 4333 9267) :=
  joined check_3072_512 check_3584_512 (by decide) (by decide) (by decide +kernel)

theorem check_0_2048 :
    Valid 7 Data7.centerNum 0 2048 (encode 7 4 9 52 230 682 1843 4546 10350) :=
  joined check_0_1024 check_1024_1024 (by decide) (by decide) (by decide +kernel)

theorem check_2048_2048 :
    Valid 7 Data7.centerNum 2048 2048 (encode 7 24 40 144 456 1278 3302 7802 17104) :=
  joined check_2048_1024 check_3072_1024 (by decide) (by decide) (by decide +kernel)

theorem check_0_4096 :
    Valid 7 Data7.centerNum 0 4096 (encode 7 28 49 196 686 1960 5145 12348 27454) :=
  joined check_0_2048 check_2048_2048 (by decide) (by decide) (by decide +kernel)

end N7

end
end Leech24.Counting
