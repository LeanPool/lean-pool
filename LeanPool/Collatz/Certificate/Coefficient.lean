/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Coefficient.Replay000
public import LeanPool.Collatz.Certificate.Coefficient.Replay001
public import LeanPool.Collatz.Certificate.Coefficient.Replay002
public import LeanPool.Collatz.Certificate.Coefficient.Replay003
public import LeanPool.Collatz.Certificate.Coefficient.Replay004
public import LeanPool.Collatz.Certificate.Coefficient.Replay005
public import LeanPool.Collatz.Certificate.Coefficient.Replay006
public import LeanPool.Collatz.Certificate.Coefficient.Replay007
public import LeanPool.Collatz.Certificate.Coefficient.Replay008
public import LeanPool.Collatz.Certificate.Coefficient.Replay009
public import LeanPool.Collatz.Certificate.Coefficient.Replay010
public import LeanPool.Collatz.Certificate.Coefficient.Replay011
public import LeanPool.Collatz.Certificate.Coefficient.Replay012
public import LeanPool.Collatz.Certificate.Coefficient.Replay013
public import LeanPool.Collatz.Certificate.Coefficient.Replay014
public import LeanPool.Collatz.Certificate.Coefficient.Replay015
public import LeanPool.Collatz.Certificate.Coefficient.Replay016
public import LeanPool.Collatz.Certificate.Coefficient.Replay017
public import LeanPool.Collatz.Certificate.Coefficient.Replay018
public import LeanPool.Collatz.Certificate.Coefficient.Replay019
public import LeanPool.Collatz.Certificate.Coefficient.Replay020
public import LeanPool.Collatz.Certificate.Coefficient.Replay021
public import LeanPool.Collatz.Certificate.Coefficient.Replay022
public import LeanPool.Collatz.Certificate.Coefficient.Replay023
public import LeanPool.Collatz.Certificate.Coefficient.Replay024
public import LeanPool.Collatz.Certificate.Coefficient.Replay025
public import LeanPool.Collatz.Certificate.Coefficient.Replay026
public import LeanPool.Collatz.Certificate.Coefficient.Replay027
public import LeanPool.Collatz.Certificate.Coefficient.Replay028
public import LeanPool.Collatz.Certificate.Coefficient.Replay029
public import LeanPool.Collatz.Certificate.Coefficient.Replay030
public import LeanPool.Collatz.Certificate.Coefficient.Replay031
public import LeanPool.Collatz.Certificate.Coefficient.Replay032
public import LeanPool.Collatz.Certificate.Coefficient.Replay033
public import LeanPool.Collatz.Certificate.Coefficient.Replay034
public import LeanPool.Collatz.Certificate.Coefficient.Replay035
public import LeanPool.Collatz.Certificate.Coefficient.Replay036
public import LeanPool.Collatz.Certificate.Coefficient.Replay037
public import LeanPool.Collatz.Certificate.Coefficient.Replay038
public import LeanPool.Collatz.Certificate.Coefficient.Replay039
public import LeanPool.Collatz.Certificate.Coefficient.Replay040
public import LeanPool.Collatz.Certificate.Coefficient.Replay041
public import LeanPool.Collatz.Certificate.Coefficient.Replay042
public import LeanPool.Collatz.Certificate.Coefficient.Replay043
public import LeanPool.Collatz.Certificate.Coefficient.Replay044
public import LeanPool.Collatz.Certificate.Coefficient.Replay045
public import LeanPool.Collatz.Certificate.Coefficient.Replay046
public import LeanPool.Collatz.Certificate.Coefficient.Replay047
public import LeanPool.Collatz.Certificate.Coefficient.Replay048
public import LeanPool.Collatz.Certificate.Coefficient.Replay049
public import LeanPool.Collatz.Certificate.Coefficient.Replay050
public import LeanPool.Collatz.Certificate.Coefficient.Replay051
public import LeanPool.Collatz.Certificate.Coefficient.Replay052
public import LeanPool.Collatz.Certificate.Coefficient.Replay053
public import LeanPool.Collatz.Certificate.Coefficient.Replay054
public import LeanPool.Collatz.Certificate.Coefficient.Replay055
public import LeanPool.Collatz.Certificate.Coefficient.Replay056
public import LeanPool.Collatz.Certificate.Coefficient.Replay057
public import LeanPool.Collatz.Certificate.Coefficient.Replay058
public import LeanPool.Collatz.Certificate.Coefficient.Replay059
public import LeanPool.Collatz.Certificate.Coefficient.Replay060
public import LeanPool.Collatz.Certificate.Coefficient.Replay061
public import LeanPool.Collatz.Certificate.Coefficient.Replay062
public import LeanPool.Collatz.Certificate.Coefficient.Replay063

/-! # Join all finite intervals -/

public section

namespace Collatz.Certificate

private theorem range_0_4096 : kallFrom (cstCheck 1000) 0 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_0_2048 coefficient_2048_4096

private theorem range_4096_8192 : kallFrom (cstCheck 1000) 4096 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_4096_6144 coefficient_6144_8192

private theorem range_0_8192 : kallFrom (cstCheck 1000) 0 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_0_4096 range_4096_8192

private theorem range_8192_12288 : kallFrom (cstCheck 1000) 8192 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_8192_10240 coefficient_10240_12288

private theorem range_12288_16384 : kallFrom (cstCheck 1000) 12288 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_12288_14336 coefficient_14336_16384

private theorem range_8192_16384 : kallFrom (cstCheck 1000) 8192 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_8192_12288 range_12288_16384

private theorem range_0_16384 : kallFrom (cstCheck 1000) 0 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_0_8192 range_8192_16384

private theorem range_16384_20480 : kallFrom (cstCheck 1000) 16384 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_16384_18432 coefficient_18432_20480

private theorem range_20480_24576 : kallFrom (cstCheck 1000) 20480 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_20480_22528 coefficient_22528_24576

private theorem range_16384_24576 : kallFrom (cstCheck 1000) 16384 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_16384_20480 range_20480_24576

private theorem range_24576_28672 : kallFrom (cstCheck 1000) 24576 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_24576_26624 coefficient_26624_28672

private theorem range_28672_32768 : kallFrom (cstCheck 1000) 28672 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_28672_30720 coefficient_30720_32768

private theorem range_24576_32768 : kallFrom (cstCheck 1000) 24576 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_24576_28672 range_28672_32768

private theorem range_16384_32768 : kallFrom (cstCheck 1000) 16384 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_16384_24576 range_24576_32768

private theorem range_0_32768 : kallFrom (cstCheck 1000) 0 32768 = true :=
  kallFrom_append (l1 := 16384) (l2 := 16384) range_0_16384 range_16384_32768

private theorem range_32768_36864 : kallFrom (cstCheck 1000) 32768 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_32768_34816 coefficient_34816_36864

private theorem range_36864_40960 : kallFrom (cstCheck 1000) 36864 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_36864_38912 coefficient_38912_40960

private theorem range_32768_40960 : kallFrom (cstCheck 1000) 32768 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_32768_36864 range_36864_40960

private theorem range_40960_45056 : kallFrom (cstCheck 1000) 40960 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_40960_43008 coefficient_43008_45056

private theorem range_45056_49152 : kallFrom (cstCheck 1000) 45056 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_45056_47104 coefficient_47104_49152

private theorem range_40960_49152 : kallFrom (cstCheck 1000) 40960 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_40960_45056 range_45056_49152

private theorem range_32768_49152 : kallFrom (cstCheck 1000) 32768 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_32768_40960 range_40960_49152

private theorem range_49152_53248 : kallFrom (cstCheck 1000) 49152 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_49152_51200 coefficient_51200_53248

private theorem range_53248_57344 : kallFrom (cstCheck 1000) 53248 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_53248_55296 coefficient_55296_57344

private theorem range_49152_57344 : kallFrom (cstCheck 1000) 49152 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_49152_53248 range_53248_57344

private theorem range_57344_61440 : kallFrom (cstCheck 1000) 57344 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_57344_59392 coefficient_59392_61440

private theorem range_61440_65536 : kallFrom (cstCheck 1000) 61440 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_61440_63488 coefficient_63488_65536

private theorem range_57344_65536 : kallFrom (cstCheck 1000) 57344 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_57344_61440 range_61440_65536

private theorem range_49152_65536 : kallFrom (cstCheck 1000) 49152 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_49152_57344 range_57344_65536

private theorem range_32768_65536 : kallFrom (cstCheck 1000) 32768 32768 = true :=
  kallFrom_append (l1 := 16384) (l2 := 16384) range_32768_49152 range_49152_65536

private theorem range_0_65536 : kallFrom (cstCheck 1000) 0 65536 = true :=
  kallFrom_append (l1 := 32768) (l2 := 32768) range_0_32768 range_32768_65536

private theorem range_65536_69632 : kallFrom (cstCheck 1000) 65536 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_65536_67584 coefficient_67584_69632

private theorem range_69632_73728 : kallFrom (cstCheck 1000) 69632 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_69632_71680 coefficient_71680_73728

private theorem range_65536_73728 : kallFrom (cstCheck 1000) 65536 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_65536_69632 range_69632_73728

private theorem range_73728_77824 : kallFrom (cstCheck 1000) 73728 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_73728_75776 coefficient_75776_77824

private theorem range_77824_81920 : kallFrom (cstCheck 1000) 77824 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_77824_79872 coefficient_79872_81920

private theorem range_73728_81920 : kallFrom (cstCheck 1000) 73728 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_73728_77824 range_77824_81920

private theorem range_65536_81920 : kallFrom (cstCheck 1000) 65536 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_65536_73728 range_73728_81920

private theorem range_81920_86016 : kallFrom (cstCheck 1000) 81920 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_81920_83968 coefficient_83968_86016

private theorem range_86016_90112 : kallFrom (cstCheck 1000) 86016 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_86016_88064 coefficient_88064_90112

private theorem range_81920_90112 : kallFrom (cstCheck 1000) 81920 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_81920_86016 range_86016_90112

private theorem range_90112_94208 : kallFrom (cstCheck 1000) 90112 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_90112_92160 coefficient_92160_94208

private theorem range_94208_98304 : kallFrom (cstCheck 1000) 94208 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_94208_96256 coefficient_96256_98304

private theorem range_90112_98304 : kallFrom (cstCheck 1000) 90112 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_90112_94208 range_94208_98304

private theorem range_81920_98304 : kallFrom (cstCheck 1000) 81920 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_81920_90112 range_90112_98304

private theorem range_65536_98304 : kallFrom (cstCheck 1000) 65536 32768 = true :=
  kallFrom_append (l1 := 16384) (l2 := 16384) range_65536_81920 range_81920_98304

private theorem range_98304_102400 : kallFrom (cstCheck 1000) 98304 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_98304_100352 coefficient_100352_102400

private theorem range_102400_106496 : kallFrom (cstCheck 1000) 102400 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_102400_104448 coefficient_104448_106496

private theorem range_98304_106496 : kallFrom (cstCheck 1000) 98304 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_98304_102400 range_102400_106496

private theorem range_106496_110592 : kallFrom (cstCheck 1000) 106496 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_106496_108544 coefficient_108544_110592

private theorem range_110592_114688 : kallFrom (cstCheck 1000) 110592 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_110592_112640 coefficient_112640_114688

private theorem range_106496_114688 : kallFrom (cstCheck 1000) 106496 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_106496_110592 range_110592_114688

private theorem range_98304_114688 : kallFrom (cstCheck 1000) 98304 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_98304_106496 range_106496_114688

private theorem range_114688_118784 : kallFrom (cstCheck 1000) 114688 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_114688_116736 coefficient_116736_118784

private theorem range_118784_122880 : kallFrom (cstCheck 1000) 118784 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_118784_120832 coefficient_120832_122880

private theorem range_114688_122880 : kallFrom (cstCheck 1000) 114688 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_114688_118784 range_118784_122880

private theorem range_122880_126976 : kallFrom (cstCheck 1000) 122880 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_122880_124928 coefficient_124928_126976

private theorem range_126976_131072 : kallFrom (cstCheck 1000) 126976 4096 = true :=
  kallFrom_append (l1 := 2048) (l2 := 2048) coefficient_126976_129024 coefficient_129024_131072

private theorem range_122880_131072 : kallFrom (cstCheck 1000) 122880 8192 = true :=
  kallFrom_append (l1 := 4096) (l2 := 4096) range_122880_126976 range_126976_131072

private theorem range_114688_131072 : kallFrom (cstCheck 1000) 114688 16384 = true :=
  kallFrom_append (l1 := 8192) (l2 := 8192) range_114688_122880 range_122880_131072

private theorem range_98304_131072 : kallFrom (cstCheck 1000) 98304 32768 = true :=
  kallFrom_append (l1 := 16384) (l2 := 16384) range_98304_114688 range_114688_131072

private theorem range_65536_131072 : kallFrom (cstCheck 1000) 65536 65536 = true :=
  kallFrom_append (l1 := 32768) (l2 := 32768) range_65536_98304 range_98304_131072

private theorem range_0_131072 : kallFrom (cstCheck 1000) 0 131072 = true :=
  kallFrom_append (l1 := 65536) (l2 := 65536) range_0_65536 range_65536_131072

theorem coefficientReplay : kallFrom (cstCheck 1000) 0 131072 = true := range_0_131072

end Collatz.Certificate
