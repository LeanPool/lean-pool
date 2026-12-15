/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0001
public import LeanPool.Collatz.Certificate.Sieve.Replay0002
public import LeanPool.Collatz.Certificate.Sieve.Replay0003
public import LeanPool.Collatz.Certificate.Sieve.Replay0004
public import LeanPool.Collatz.Certificate.Sieve.Replay0005
public import LeanPool.Collatz.Certificate.Sieve.Replay0006
public import LeanPool.Collatz.Certificate.Sieve.Replay0007
public import LeanPool.Collatz.Certificate.Sieve.Replay0008
public import LeanPool.Collatz.Certificate.Sieve.Replay0009
public import LeanPool.Collatz.Certificate.Sieve.Replay0010
public import LeanPool.Collatz.Certificate.Sieve.Replay0011
public import LeanPool.Collatz.Certificate.Sieve.Replay0012
public import LeanPool.Collatz.Certificate.Sieve.Replay0013
public import LeanPool.Collatz.Certificate.Sieve.Replay0014
public import LeanPool.Collatz.Certificate.Sieve.Replay0015
public import LeanPool.Collatz.Certificate.Sieve.Replay0016
public import LeanPool.Collatz.Certificate.Sieve.Replay0017
public import LeanPool.Collatz.Certificate.Sieve.Replay0018
public import LeanPool.Collatz.Certificate.Sieve.Replay0019
public import LeanPool.Collatz.Certificate.Sieve.Replay0020
public import LeanPool.Collatz.Certificate.Sieve.Replay0021
public import LeanPool.Collatz.Certificate.Sieve.Replay0022
public import LeanPool.Collatz.Certificate.Sieve.Replay0023
public import LeanPool.Collatz.Certificate.Sieve.Replay0024
public import LeanPool.Collatz.Certificate.Sieve.Replay0025
public import LeanPool.Collatz.Certificate.Sieve.Replay0026
public import LeanPool.Collatz.Certificate.Sieve.Replay0027
public import LeanPool.Collatz.Certificate.Sieve.Replay0028
public import LeanPool.Collatz.Certificate.Sieve.Replay0029
public import LeanPool.Collatz.Certificate.Sieve.Replay0030
public import LeanPool.Collatz.Certificate.Sieve.Replay0031
public import LeanPool.Collatz.Certificate.Sieve.Replay0032
public import LeanPool.Collatz.Certificate.Sieve.Replay0033
public import LeanPool.Collatz.Certificate.Sieve.Replay0034
public import LeanPool.Collatz.Certificate.Sieve.Replay0035
public import LeanPool.Collatz.Certificate.Sieve.Replay0036
public import LeanPool.Collatz.Certificate.Sieve.Replay0037
public import LeanPool.Collatz.Certificate.Sieve.Replay0038
public import LeanPool.Collatz.Certificate.Sieve.Replay0039
public import LeanPool.Collatz.Certificate.Sieve.Replay0040
public import LeanPool.Collatz.Certificate.Sieve.Replay0041
public import LeanPool.Collatz.Certificate.Sieve.Replay0042
public import LeanPool.Collatz.Certificate.Sieve.Replay0043
public import LeanPool.Collatz.Certificate.Sieve.Replay0044
public import LeanPool.Collatz.Certificate.Sieve.Replay0045
public import LeanPool.Collatz.Certificate.Sieve.Replay0046
public import LeanPool.Collatz.Certificate.Sieve.Replay0047
public import LeanPool.Collatz.Certificate.Sieve.Replay0048
public import LeanPool.Collatz.Certificate.Sieve.Replay0049
public import LeanPool.Collatz.Certificate.Sieve.Replay0050
public import LeanPool.Collatz.Certificate.Sieve.Replay0051
public import LeanPool.Collatz.Certificate.Sieve.Replay0052
public import LeanPool.Collatz.Certificate.Sieve.Replay0053
public import LeanPool.Collatz.Certificate.Sieve.Replay0054
public import LeanPool.Collatz.Certificate.Sieve.Replay0055
public import LeanPool.Collatz.Certificate.Sieve.Replay0056
public import LeanPool.Collatz.Certificate.Sieve.Replay0057
public import LeanPool.Collatz.Certificate.Sieve.Replay0058
public import LeanPool.Collatz.Certificate.Sieve.Replay0059
public import LeanPool.Collatz.Certificate.Sieve.Replay0060
public import LeanPool.Collatz.Certificate.Sieve.Replay0061
public import LeanPool.Collatz.Certificate.Sieve.Replay0062
public import LeanPool.Collatz.Certificate.Sieve.Replay0063
public import LeanPool.Collatz.Certificate.Sieve.Replay0064
public import LeanPool.Collatz.Certificate.Sieve.Replay0065
public import LeanPool.Collatz.Certificate.Sieve.Replay0066
public import LeanPool.Collatz.Certificate.Sieve.Replay0067
public import LeanPool.Collatz.Certificate.Sieve.Replay0068
public import LeanPool.Collatz.Certificate.Sieve.Replay0069
public import LeanPool.Collatz.Certificate.Sieve.Replay0070
public import LeanPool.Collatz.Certificate.Sieve.Replay0071
public import LeanPool.Collatz.Certificate.Sieve.Replay0072
public import LeanPool.Collatz.Certificate.Sieve.Replay0073
public import LeanPool.Collatz.Certificate.Sieve.Replay0074
public import LeanPool.Collatz.Certificate.Sieve.Replay0075
public import LeanPool.Collatz.Certificate.Sieve.Replay0076
public import LeanPool.Collatz.Certificate.Sieve.Replay0077
public import LeanPool.Collatz.Certificate.Sieve.Replay0078
public import LeanPool.Collatz.Certificate.Sieve.Replay0079
public import LeanPool.Collatz.Certificate.Sieve.Replay0080
public import LeanPool.Collatz.Certificate.Sieve.Replay0081
public import LeanPool.Collatz.Certificate.Sieve.Replay0082
public import LeanPool.Collatz.Certificate.Sieve.Replay0083
public import LeanPool.Collatz.Certificate.Sieve.Replay0084
public import LeanPool.Collatz.Certificate.Sieve.Replay0085
public import LeanPool.Collatz.Certificate.Sieve.Replay0086
public import LeanPool.Collatz.Certificate.Sieve.Replay0087
public import LeanPool.Collatz.Certificate.Sieve.Replay0088
public import LeanPool.Collatz.Certificate.Sieve.Replay0089
public import LeanPool.Collatz.Certificate.Sieve.Replay0090
public import LeanPool.Collatz.Certificate.Sieve.Replay0091
public import LeanPool.Collatz.Certificate.Sieve.Replay0092
public import LeanPool.Collatz.Certificate.Sieve.Replay0093

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_27 :
    boundedSieve 434 1000 8 16 27 = true :=
  boundedSieve_of_children class_17_27 class_17_65563

private theorem class_15_27 :
    boundedSieve 434 1000 9 15 27 = true :=
  boundedSieve_of_children class_16_27 class_16_32795

private theorem class_14_27 :
    boundedSieve 434 1000 10 14 27 = true :=
  boundedSieve_of_children class_15_27 class_15_16411

private theorem class_16_8219 :
    boundedSieve 434 1000 8 16 8219 = true :=
  boundedSieve_of_children class_17_8219 class_17_73755

private theorem class_16_40987 :
    boundedSieve 434 1000 8 16 40987 = true :=
  boundedSieve_of_children class_17_40987 class_17_106523

private theorem class_15_8219 :
    boundedSieve 434 1000 9 15 8219 = true :=
  boundedSieve_of_children class_16_8219 class_16_40987

private theorem class_16_24603 :
    boundedSieve 434 1000 8 16 24603 = true :=
  boundedSieve_of_children class_17_24603 class_17_90139

private theorem class_15_24603 :
    boundedSieve 434 1000 9 15 24603 = true :=
  boundedSieve_of_children class_16_24603 class_16_57371

private theorem class_14_8219 :
    boundedSieve 434 1000 10 14 8219 = true :=
  boundedSieve_of_children class_15_8219 class_15_24603

private theorem class_13_27 :
    boundedSieve 434 1000 11 13 27 = true :=
  boundedSieve_of_children class_14_27 class_14_8219

private theorem class_16_28699 :
    boundedSieve 434 1000 8 16 28699 = true :=
  boundedSieve_of_children class_17_28699 class_17_94235

private theorem class_15_28699 :
    boundedSieve 434 1000 9 15 28699 = true :=
  boundedSieve_of_children class_16_28699 class_16_61467

private theorem class_14_12315 :
    boundedSieve 434 1000 10 14 12315 = true :=
  boundedSieve_of_children class_15_12315 class_15_28699

private theorem class_13_4123 :
    boundedSieve 434 1000 11 13 4123 = true :=
  boundedSieve_of_children class_14_4123 class_14_12315

private theorem class_12_27 :
    boundedSieve 434 1000 12 12 27 = true :=
  boundedSieve_of_children class_13_27 class_13_4123

private theorem class_16_6171 :
    boundedSieve 434 1000 8 16 6171 = true :=
  boundedSieve_of_children class_17_6171 class_17_71707

private theorem class_15_6171 :
    boundedSieve 434 1000 9 15 6171 = true :=
  boundedSieve_of_children class_16_6171 class_16_38939

private theorem class_14_6171 :
    boundedSieve 434 1000 10 14 6171 = true :=
  boundedSieve_of_children class_15_6171 class_15_22555

private theorem class_13_6171 :
    boundedSieve 434 1000 11 13 6171 = true :=
  boundedSieve_of_children class_14_6171 class_14_14363

private theorem class_12_2075 :
    boundedSieve 434 1000 12 12 2075 = true :=
  boundedSieve_of_children class_13_2075 class_13_6171

private theorem class_11_27 :
    boundedSieve 434 1000 13 11 27 = true :=
  boundedSieve_of_children class_12_27 class_12_2075

private theorem class_16_33819 :
    boundedSieve 434 1000 8 16 33819 = true :=
  boundedSieve_of_children class_17_33819 class_17_99355

private theorem class_15_1051 :
    boundedSieve 434 1000 9 15 1051 = true :=
  boundedSieve_of_children class_16_1051 class_16_33819

private theorem class_16_17435 :
    boundedSieve 434 1000 8 16 17435 = true :=
  boundedSieve_of_children class_17_17435 class_17_82971

private theorem class_16_50203 :
    boundedSieve 434 1000 8 16 50203 = true :=
  boundedSieve_of_children class_17_50203 class_17_115739

private theorem class_15_17435 :
    boundedSieve 434 1000 9 15 17435 = true :=
  boundedSieve_of_children class_16_17435 class_16_50203

private theorem class_14_1051 :
    boundedSieve 434 1000 10 14 1051 = true :=
  boundedSieve_of_children class_15_1051 class_15_17435

private theorem class_16_9243 :
    boundedSieve 434 1000 8 16 9243 = true :=
  boundedSieve_of_children class_17_9243 class_17_74779

private theorem class_16_42011 :
    boundedSieve 434 1000 8 16 42011 = true :=
  boundedSieve_of_children class_17_42011 class_17_107547

private theorem class_15_9243 :
    boundedSieve 434 1000 9 15 9243 = true :=
  boundedSieve_of_children class_16_9243 class_16_42011

private theorem class_16_25627 :
    boundedSieve 434 1000 8 16 25627 = true :=
  boundedSieve_of_children class_17_25627 class_17_91163

private theorem class_16_58395 :
    boundedSieve 434 1000 8 16 58395 = true :=
  boundedSieve_of_children class_17_58395 class_17_123931

private theorem class_15_25627 :
    boundedSieve 434 1000 9 15 25627 = true :=
  boundedSieve_of_children class_16_25627 class_16_58395

private theorem class_14_9243 :
    boundedSieve 434 1000 10 14 9243 = true :=
  boundedSieve_of_children class_15_9243 class_15_25627

private theorem class_13_1051 :
    boundedSieve 434 1000 11 13 1051 = true :=
  boundedSieve_of_children class_14_1051 class_14_9243

private theorem class_16_5147 :
    boundedSieve 434 1000 8 16 5147 = true :=
  boundedSieve_of_children class_17_5147 class_17_70683

private theorem class_16_37915 :
    boundedSieve 434 1000 8 16 37915 = true :=
  boundedSieve_of_children class_17_37915 class_17_103451

private theorem class_15_5147 :
    boundedSieve 434 1000 9 15 5147 = true :=
  boundedSieve_of_children class_16_5147 class_16_37915

private theorem class_16_21531 :
    boundedSieve 434 1000 8 16 21531 = true :=
  boundedSieve_of_children class_17_21531 class_17_87067

private theorem class_15_21531 :
    boundedSieve 434 1000 9 15 21531 = true :=
  boundedSieve_of_children class_16_21531 class_16_54299

private theorem class_14_5147 :
    boundedSieve 434 1000 10 14 5147 = true :=
  boundedSieve_of_children class_15_5147 class_15_21531

private theorem class_16_62491 :
    boundedSieve 434 1000 8 16 62491 = true :=
  boundedSieve_of_children class_17_62491 class_17_128027

private theorem class_15_29723 :
    boundedSieve 434 1000 9 15 29723 = true :=
  boundedSieve_of_children class_16_29723 class_16_62491

private theorem class_14_13339 :
    boundedSieve 434 1000 10 14 13339 = true :=
  boundedSieve_of_children class_15_13339 class_15_29723

private theorem class_13_5147 :
    boundedSieve 434 1000 11 13 5147 = true :=
  boundedSieve_of_children class_14_5147 class_14_13339

private theorem class_12_1051 :
    boundedSieve 434 1000 12 12 1051 = true :=
  boundedSieve_of_children class_13_1051 class_13_5147

private theorem class_16_35867 :
    boundedSieve 434 1000 8 16 35867 = true :=
  boundedSieve_of_children class_17_35867 class_17_101403

private theorem class_15_3099 :
    boundedSieve 434 1000 9 15 3099 = true :=
  boundedSieve_of_children class_16_3099 class_16_35867

private theorem class_16_19483 :
    boundedSieve 434 1000 8 16 19483 = true :=
  boundedSieve_of_children class_17_19483 class_17_85019

private theorem class_16_52251 :
    boundedSieve 434 1000 8 16 52251 = true :=
  boundedSieve_of_children class_17_52251 class_17_117787

private theorem class_15_19483 :
    boundedSieve 434 1000 9 15 19483 = true :=
  boundedSieve_of_children class_16_19483 class_16_52251

private theorem class_14_3099 :
    boundedSieve 434 1000 10 14 3099 = true :=
  boundedSieve_of_children class_15_3099 class_15_19483

private theorem class_16_11291 :
    boundedSieve 434 1000 8 16 11291 = true :=
  boundedSieve_of_children class_17_11291 class_17_76827

private theorem class_15_11291 :
    boundedSieve 434 1000 9 15 11291 = true :=
  boundedSieve_of_children class_16_11291 class_16_44059

private theorem class_14_11291 :
    boundedSieve 434 1000 10 14 11291 = true :=
  boundedSieve_of_children class_15_11291 class_15_27675

private theorem class_13_3099 :
    boundedSieve 434 1000 11 13 3099 = true :=
  boundedSieve_of_children class_14_3099 class_14_11291

private theorem class_16_39963 :
    boundedSieve 434 1000 8 16 39963 = true :=
  boundedSieve_of_children class_17_39963 class_17_105499

private theorem class_15_7195 :
    boundedSieve 434 1000 9 15 7195 = true :=
  boundedSieve_of_children class_16_7195 class_16_39963

private theorem class_14_7195 :
    boundedSieve 434 1000 10 14 7195 = true :=
  boundedSieve_of_children class_15_7195 class_15_23579

private theorem class_13_7195 :
    boundedSieve 434 1000 11 13 7195 = true :=
  boundedSieve_of_children class_14_7195 class_14_15387

private theorem class_12_3099 :
    boundedSieve 434 1000 12 12 3099 = true :=
  boundedSieve_of_children class_13_3099 class_13_7195

private theorem class_11_1051 :
    boundedSieve 434 1000 13 11 1051 = true :=
  boundedSieve_of_children class_12_1051 class_12_3099

private theorem class_10_27 :
    boundedSieve 434 1000 14 10 27 = true :=
  boundedSieve_of_children class_11_27 class_11_1051

private theorem class_16_31 :
    boundedSieve 434 1000 8 16 31 = true :=
  boundedSieve_of_children class_17_31 class_17_65567

private theorem class_15_31 :
    boundedSieve 434 1000 9 15 31 = true :=
  boundedSieve_of_children class_16_31 class_16_32799

private theorem class_16_16415 :
    boundedSieve 434 1000 8 16 16415 = true :=
  boundedSieve_of_children class_17_16415 class_17_81951

private theorem class_16_49183 :
    boundedSieve 434 1000 8 16 49183 = true :=
  boundedSieve_of_children class_17_49183 class_17_114719

private theorem class_15_16415 :
    boundedSieve 434 1000 9 15 16415 = true :=
  boundedSieve_of_children class_16_16415 class_16_49183

private theorem class_14_31 :
    boundedSieve 434 1000 10 14 31 = true :=
  boundedSieve_of_children class_15_31 class_15_16415

private theorem class_16_40991 :
    boundedSieve 434 1000 8 16 40991 = true :=
  boundedSieve_of_children class_17_40991 class_17_106527

private theorem class_15_8223 :
    boundedSieve 434 1000 9 15 8223 = true :=
  boundedSieve_of_children class_16_8223 class_16_40991

private theorem class_14_8223 :
    boundedSieve 434 1000 10 14 8223 = true :=
  boundedSieve_of_children class_15_8223 class_15_24607

private theorem class_13_31 :
    boundedSieve 434 1000 11 13 31 = true :=
  boundedSieve_of_children class_14_31 class_14_8223

private theorem class_16_4127 :
    boundedSieve 434 1000 8 16 4127 = true :=
  boundedSieve_of_children class_17_4127 class_17_69663

private theorem class_15_4127 :
    boundedSieve 434 1000 9 15 4127 = true :=
  boundedSieve_of_children class_16_4127 class_16_36895

private theorem class_14_4127 :
    boundedSieve 434 1000 10 14 4127 = true :=
  boundedSieve_of_children class_15_4127 class_15_20511

private theorem class_13_4127 :
    boundedSieve 434 1000 11 13 4127 = true :=
  boundedSieve_of_children class_14_4127 class_14_12319

private theorem class_12_31 :
    boundedSieve 434 1000 12 12 31 = true :=
  boundedSieve_of_children class_13_31 class_13_4127

private theorem class_16_47135 :
    boundedSieve 434 1000 8 16 47135 = true :=
  boundedSieve_of_children class_17_47135 class_17_112671

private theorem class_15_14367 :
    boundedSieve 434 1000 9 15 14367 = true :=
  boundedSieve_of_children class_16_14367 class_16_47135

private theorem class_14_14367 :
    boundedSieve 434 1000 10 14 14367 = true :=
  boundedSieve_of_children class_15_14367 class_15_30751

private theorem class_13_6175 :
    boundedSieve 434 1000 11 13 6175 = true :=
  boundedSieve_of_children class_14_6175 class_14_14367

private theorem class_12_2079 :
    boundedSieve 434 1000 12 12 2079 = true :=
  boundedSieve_of_children class_13_2079 class_13_6175

private theorem class_11_31 :
    boundedSieve 434 1000 13 11 31 = true :=
  boundedSieve_of_children class_12_31 class_12_2079

private theorem class_16_1055 :
    boundedSieve 434 1000 8 16 1055 = true :=
  boundedSieve_of_children class_17_1055 class_17_66591

private theorem class_16_33823 :
    boundedSieve 434 1000 8 16 33823 = true :=
  boundedSieve_of_children class_17_33823 class_17_99359

private theorem class_15_1055 :
    boundedSieve 434 1000 9 15 1055 = true :=
  boundedSieve_of_children class_16_1055 class_16_33823

private theorem class_16_17439 :
    boundedSieve 434 1000 8 16 17439 = true :=
  boundedSieve_of_children class_17_17439 class_17_82975

private theorem class_16_50207 :
    boundedSieve 434 1000 8 16 50207 = true :=
  boundedSieve_of_children class_17_50207 class_17_115743

private theorem class_15_17439 :
    boundedSieve 434 1000 9 15 17439 = true :=
  boundedSieve_of_children class_16_17439 class_16_50207

private theorem class_14_1055 :
    boundedSieve 434 1000 10 14 1055 = true :=
  boundedSieve_of_children class_15_1055 class_15_17439

private theorem class_16_9247 :
    boundedSieve 434 1000 8 16 9247 = true :=
  boundedSieve_of_children class_17_9247 class_17_74783

private theorem class_15_9247 :
    boundedSieve 434 1000 9 15 9247 = true :=
  boundedSieve_of_children class_16_9247 class_16_42015

private theorem class_16_25631 :
    boundedSieve 434 1000 8 16 25631 = true :=
  boundedSieve_of_children class_17_25631 class_17_91167

private theorem class_16_58399 :
    boundedSieve 434 1000 8 16 58399 = true :=
  boundedSieve_of_children class_17_58399 class_17_123935

private theorem class_15_25631 :
    boundedSieve 434 1000 9 15 25631 = true :=
  boundedSieve_of_children class_16_25631 class_16_58399

private theorem class_14_9247 :
    boundedSieve 434 1000 10 14 9247 = true :=
  boundedSieve_of_children class_15_9247 class_15_25631

private theorem class_13_1055 :
    boundedSieve 434 1000 11 13 1055 = true :=
  boundedSieve_of_children class_14_1055 class_14_9247

private theorem class_16_37919 :
    boundedSieve 434 1000 8 16 37919 = true :=
  boundedSieve_of_children class_17_37919 class_17_103455

private theorem class_15_5151 :
    boundedSieve 434 1000 9 15 5151 = true :=
  boundedSieve_of_children class_16_5151 class_16_37919

private theorem class_14_5151 :
    boundedSieve 434 1000 10 14 5151 = true :=
  boundedSieve_of_children class_15_5151 class_15_21535

private theorem class_16_13343 :
    boundedSieve 434 1000 8 16 13343 = true :=
  boundedSieve_of_children class_17_13343 class_17_78879

private theorem class_16_46111 :
    boundedSieve 434 1000 8 16 46111 = true :=
  boundedSieve_of_children class_17_46111 class_17_111647

private theorem class_15_13343 :
    boundedSieve 434 1000 9 15 13343 = true :=
  boundedSieve_of_children class_16_13343 class_16_46111

private theorem class_16_62495 :
    boundedSieve 434 1000 8 16 62495 = true :=
  boundedSieve_of_children class_17_62495 class_17_128031

private theorem class_15_29727 :
    boundedSieve 434 1000 9 15 29727 = true :=
  boundedSieve_of_children class_16_29727 class_16_62495

private theorem class_14_13343 :
    boundedSieve 434 1000 10 14 13343 = true :=
  boundedSieve_of_children class_15_13343 class_15_29727

private theorem class_13_5151 :
    boundedSieve 434 1000 11 13 5151 = true :=
  boundedSieve_of_children class_14_5151 class_14_13343

private theorem class_12_1055 :
    boundedSieve 434 1000 12 12 1055 = true :=
  boundedSieve_of_children class_13_1055 class_13_5151

private theorem class_16_52255 :
    boundedSieve 434 1000 8 16 52255 = true :=
  boundedSieve_of_children class_17_52255 class_17_117791

private theorem class_15_19487 :
    boundedSieve 434 1000 9 15 19487 = true :=
  boundedSieve_of_children class_16_19487 class_16_52255

private theorem class_14_3103 :
    boundedSieve 434 1000 10 14 3103 = true :=
  boundedSieve_of_children class_15_3103 class_15_19487

private theorem class_16_11295 :
    boundedSieve 434 1000 8 16 11295 = true :=
  boundedSieve_of_children class_17_11295 class_17_76831

private theorem class_15_11295 :
    boundedSieve 434 1000 9 15 11295 = true :=
  boundedSieve_of_children class_16_11295 class_16_44063

private theorem class_16_27679 :
    boundedSieve 434 1000 8 16 27679 = true :=
  boundedSieve_of_children class_17_27679 class_17_93215

private theorem class_16_60447 :
    boundedSieve 434 1000 8 16 60447 = true :=
  boundedSieve_of_children class_17_60447 class_17_125983

private theorem class_15_27679 :
    boundedSieve 434 1000 9 15 27679 = true :=
  boundedSieve_of_children class_16_27679 class_16_60447

private theorem class_14_11295 :
    boundedSieve 434 1000 10 14 11295 = true :=
  boundedSieve_of_children class_15_11295 class_15_27679

private theorem class_13_3103 :
    boundedSieve 434 1000 11 13 3103 = true :=
  boundedSieve_of_children class_14_3103 class_14_11295

private theorem class_16_15391 :
    boundedSieve 434 1000 8 16 15391 = true :=
  boundedSieve_of_children class_17_15391 class_17_80927

private theorem class_15_15391 :
    boundedSieve 434 1000 9 15 15391 = true :=
  boundedSieve_of_children class_16_15391 class_16_48159

private theorem class_14_15391 :
    boundedSieve 434 1000 10 14 15391 = true :=
  boundedSieve_of_children class_15_15391 class_15_31775

private theorem class_13_7199 :
    boundedSieve 434 1000 11 13 7199 = true :=
  boundedSieve_of_children class_14_7199 class_14_15391

private theorem class_12_3103 :
    boundedSieve 434 1000 12 12 3103 = true :=
  boundedSieve_of_children class_13_3103 class_13_7199

private theorem class_11_1055 :
    boundedSieve 434 1000 13 11 1055 = true :=
  boundedSieve_of_children class_12_1055 class_12_3103

private theorem class_10_31 :
    boundedSieve 434 1000 14 10 31 = true :=
  boundedSieve_of_children class_11_31 class_11_1055

private theorem singleton_16 : kallFrom (boundedSieve 434 1000 14 10) 16 1 = true :=
  kallFrom_single class_10_16

private theorem singleton_17 : kallFrom (boundedSieve 434 1000 14 10) 17 1 = true :=
  kallFrom_single class_10_17

private theorem range_16_18 : kallFrom (boundedSieve 434 1000 14 10) 16 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_16 singleton_17

private theorem singleton_18 : kallFrom (boundedSieve 434 1000 14 10) 18 1 = true :=
  kallFrom_single class_10_18

private theorem singleton_19 : kallFrom (boundedSieve 434 1000 14 10) 19 1 = true :=
  kallFrom_single class_10_19

private theorem range_18_20 : kallFrom (boundedSieve 434 1000 14 10) 18 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_18 singleton_19

private theorem range_16_20 : kallFrom (boundedSieve 434 1000 14 10) 16 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_16_18 range_18_20

private theorem singleton_20 : kallFrom (boundedSieve 434 1000 14 10) 20 1 = true :=
  kallFrom_single class_10_20

private theorem singleton_21 : kallFrom (boundedSieve 434 1000 14 10) 21 1 = true :=
  kallFrom_single class_10_21

private theorem range_20_22 : kallFrom (boundedSieve 434 1000 14 10) 20 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_20 singleton_21

private theorem singleton_22 : kallFrom (boundedSieve 434 1000 14 10) 22 1 = true :=
  kallFrom_single class_10_22

private theorem singleton_23 : kallFrom (boundedSieve 434 1000 14 10) 23 1 = true :=
  kallFrom_single class_10_23

private theorem range_22_24 : kallFrom (boundedSieve 434 1000 14 10) 22 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_22 singleton_23

private theorem range_20_24 : kallFrom (boundedSieve 434 1000 14 10) 20 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_20_22 range_22_24

private theorem range_16_24 : kallFrom (boundedSieve 434 1000 14 10) 16 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_16_20 range_20_24

private theorem singleton_24 : kallFrom (boundedSieve 434 1000 14 10) 24 1 = true :=
  kallFrom_single class_10_24

private theorem singleton_25 : kallFrom (boundedSieve 434 1000 14 10) 25 1 = true :=
  kallFrom_single class_10_25

private theorem range_24_26 : kallFrom (boundedSieve 434 1000 14 10) 24 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_24 singleton_25

private theorem singleton_26 : kallFrom (boundedSieve 434 1000 14 10) 26 1 = true :=
  kallFrom_single class_10_26

private theorem singleton_27 : kallFrom (boundedSieve 434 1000 14 10) 27 1 = true :=
  kallFrom_single class_10_27

private theorem range_26_28 : kallFrom (boundedSieve 434 1000 14 10) 26 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_26 singleton_27

private theorem range_24_28 : kallFrom (boundedSieve 434 1000 14 10) 24 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_24_26 range_26_28

private theorem singleton_28 : kallFrom (boundedSieve 434 1000 14 10) 28 1 = true :=
  kallFrom_single class_10_28

private theorem singleton_29 : kallFrom (boundedSieve 434 1000 14 10) 29 1 = true :=
  kallFrom_single class_10_29

private theorem range_28_30 : kallFrom (boundedSieve 434 1000 14 10) 28 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_28 singleton_29

private theorem singleton_30 : kallFrom (boundedSieve 434 1000 14 10) 30 1 = true :=
  kallFrom_single class_10_30

private theorem singleton_31 : kallFrom (boundedSieve 434 1000 14 10) 31 1 = true :=
  kallFrom_single class_10_31

private theorem range_30_32 : kallFrom (boundedSieve 434 1000 14 10) 30 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_30 singleton_31

private theorem range_28_32 : kallFrom (boundedSieve 434 1000 14 10) 28 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_28_30 range_30_32

private theorem range_24_32 : kallFrom (boundedSieve 434 1000 14 10) 24 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_24_28 range_28_32

private theorem range_16_32 : kallFrom (boundedSieve 434 1000 14 10) 16 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_16_24 range_24_32

theorem block_16_32 : kallFrom (boundedSieve 434 1000 14 10) 16 16 = true := range_16_32

end Collatz.Certificate
