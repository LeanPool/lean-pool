/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0147
public import LeanPool.Collatz.Certificate.Sieve.Replay0148
public import LeanPool.Collatz.Certificate.Sieve.Replay0149
public import LeanPool.Collatz.Certificate.Sieve.Replay0150
public import LeanPool.Collatz.Certificate.Sieve.Replay0151
public import LeanPool.Collatz.Certificate.Sieve.Replay0152
public import LeanPool.Collatz.Certificate.Sieve.Replay0153
public import LeanPool.Collatz.Certificate.Sieve.Replay0154
public import LeanPool.Collatz.Certificate.Sieve.Replay0155
public import LeanPool.Collatz.Certificate.Sieve.Replay0156
public import LeanPool.Collatz.Certificate.Sieve.Replay0157
public import LeanPool.Collatz.Certificate.Sieve.Replay0158
public import LeanPool.Collatz.Certificate.Sieve.Replay0159
public import LeanPool.Collatz.Certificate.Sieve.Replay0160
public import LeanPool.Collatz.Certificate.Sieve.Replay0161
public import LeanPool.Collatz.Certificate.Sieve.Replay0162
public import LeanPool.Collatz.Certificate.Sieve.Replay0163
public import LeanPool.Collatz.Certificate.Sieve.Replay0164
public import LeanPool.Collatz.Certificate.Sieve.Replay0165
public import LeanPool.Collatz.Certificate.Sieve.Replay0166
public import LeanPool.Collatz.Certificate.Sieve.Replay0167
public import LeanPool.Collatz.Certificate.Sieve.Replay0168
public import LeanPool.Collatz.Certificate.Sieve.Replay0169
public import LeanPool.Collatz.Certificate.Sieve.Replay0170
public import LeanPool.Collatz.Certificate.Sieve.Replay0171
public import LeanPool.Collatz.Certificate.Sieve.Replay0172
public import LeanPool.Collatz.Certificate.Sieve.Replay0173
public import LeanPool.Collatz.Certificate.Sieve.Replay0174
public import LeanPool.Collatz.Certificate.Sieve.Replay0175
public import LeanPool.Collatz.Certificate.Sieve.Replay0176
public import LeanPool.Collatz.Certificate.Sieve.Replay0177
public import LeanPool.Collatz.Certificate.Sieve.Replay0178
public import LeanPool.Collatz.Certificate.Sieve.Replay0179
public import LeanPool.Collatz.Certificate.Sieve.Replay0180
public import LeanPool.Collatz.Certificate.Sieve.Replay0181
public import LeanPool.Collatz.Certificate.Sieve.Replay0182
public import LeanPool.Collatz.Certificate.Sieve.Replay0183
public import LeanPool.Collatz.Certificate.Sieve.Replay0184
public import LeanPool.Collatz.Certificate.Sieve.Replay0185
public import LeanPool.Collatz.Certificate.Sieve.Replay0186
public import LeanPool.Collatz.Certificate.Sieve.Replay0187
public import LeanPool.Collatz.Certificate.Sieve.Replay0188
public import LeanPool.Collatz.Certificate.Sieve.Replay0189
public import LeanPool.Collatz.Certificate.Sieve.Replay0190
public import LeanPool.Collatz.Certificate.Sieve.Replay0191
public import LeanPool.Collatz.Certificate.Sieve.Replay0192
public import LeanPool.Collatz.Certificate.Sieve.Replay0193
public import LeanPool.Collatz.Certificate.Sieve.Replay0194
public import LeanPool.Collatz.Certificate.Sieve.Replay0195

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_16475 :
    boundedSieve 434 1000 8 16 16475 = true :=
  boundedSieve_of_children class_17_16475 class_17_82011

private theorem class_15_16475 :
    boundedSieve 434 1000 9 15 16475 = true :=
  boundedSieve_of_children class_16_16475 class_16_49243

private theorem class_14_91 :
    boundedSieve 434 1000 10 14 91 = true :=
  boundedSieve_of_children class_15_91 class_15_16475

private theorem class_16_41051 :
    boundedSieve 434 1000 8 16 41051 = true :=
  boundedSieve_of_children class_17_41051 class_17_106587

private theorem class_15_8283 :
    boundedSieve 434 1000 9 15 8283 = true :=
  boundedSieve_of_children class_16_8283 class_16_41051

private theorem class_16_24667 :
    boundedSieve 434 1000 8 16 24667 = true :=
  boundedSieve_of_children class_17_24667 class_17_90203

private theorem class_16_57435 :
    boundedSieve 434 1000 8 16 57435 = true :=
  boundedSieve_of_children class_17_57435 class_17_122971

private theorem class_15_24667 :
    boundedSieve 434 1000 9 15 24667 = true :=
  boundedSieve_of_children class_16_24667 class_16_57435

private theorem class_14_8283 :
    boundedSieve 434 1000 10 14 8283 = true :=
  boundedSieve_of_children class_15_8283 class_15_24667

private theorem class_13_91 :
    boundedSieve 434 1000 11 13 91 = true :=
  boundedSieve_of_children class_14_91 class_14_8283

private theorem class_16_45147 :
    boundedSieve 434 1000 8 16 45147 = true :=
  boundedSieve_of_children class_17_45147 class_17_110683

private theorem class_15_12379 :
    boundedSieve 434 1000 9 15 12379 = true :=
  boundedSieve_of_children class_16_12379 class_16_45147

private theorem class_14_12379 :
    boundedSieve 434 1000 10 14 12379 = true :=
  boundedSieve_of_children class_15_12379 class_15_28763

private theorem class_13_4187 :
    boundedSieve 434 1000 11 13 4187 = true :=
  boundedSieve_of_children class_14_4187 class_14_12379

private theorem class_12_91 :
    boundedSieve 434 1000 12 12 91 = true :=
  boundedSieve_of_children class_13_91 class_13_4187

private theorem class_16_2139 :
    boundedSieve 434 1000 8 16 2139 = true :=
  boundedSieve_of_children class_17_2139 class_17_67675

private theorem class_15_2139 :
    boundedSieve 434 1000 9 15 2139 = true :=
  boundedSieve_of_children class_16_2139 class_16_34907

private theorem class_14_2139 :
    boundedSieve 434 1000 10 14 2139 = true :=
  boundedSieve_of_children class_15_2139 class_15_18523

private theorem class_16_10331 :
    boundedSieve 434 1000 8 16 10331 = true :=
  boundedSieve_of_children class_17_10331 class_17_75867

private theorem class_16_43099 :
    boundedSieve 434 1000 8 16 43099 = true :=
  boundedSieve_of_children class_17_43099 class_17_108635

private theorem class_15_10331 :
    boundedSieve 434 1000 9 15 10331 = true :=
  boundedSieve_of_children class_16_10331 class_16_43099

private theorem class_16_26715 :
    boundedSieve 434 1000 8 16 26715 = true :=
  boundedSieve_of_children class_17_26715 class_17_92251

private theorem class_15_26715 :
    boundedSieve 434 1000 9 15 26715 = true :=
  boundedSieve_of_children class_16_26715 class_16_59483

private theorem class_14_10331 :
    boundedSieve 434 1000 10 14 10331 = true :=
  boundedSieve_of_children class_15_10331 class_15_26715

private theorem class_13_2139 :
    boundedSieve 434 1000 11 13 2139 = true :=
  boundedSieve_of_children class_14_2139 class_14_10331

private theorem class_16_39003 :
    boundedSieve 434 1000 8 16 39003 = true :=
  boundedSieve_of_children class_17_39003 class_17_104539

private theorem class_15_6235 :
    boundedSieve 434 1000 9 15 6235 = true :=
  boundedSieve_of_children class_16_6235 class_16_39003

private theorem class_16_22619 :
    boundedSieve 434 1000 8 16 22619 = true :=
  boundedSieve_of_children class_17_22619 class_17_88155

private theorem class_16_55387 :
    boundedSieve 434 1000 8 16 55387 = true :=
  boundedSieve_of_children class_17_55387 class_17_120923

private theorem class_15_22619 :
    boundedSieve 434 1000 9 15 22619 = true :=
  boundedSieve_of_children class_16_22619 class_16_55387

private theorem class_14_6235 :
    boundedSieve 434 1000 10 14 6235 = true :=
  boundedSieve_of_children class_15_6235 class_15_22619

private theorem class_16_14427 :
    boundedSieve 434 1000 8 16 14427 = true :=
  boundedSieve_of_children class_17_14427 class_17_79963

private theorem class_16_47195 :
    boundedSieve 434 1000 8 16 47195 = true :=
  boundedSieve_of_children class_17_47195 class_17_112731

private theorem class_15_14427 :
    boundedSieve 434 1000 9 15 14427 = true :=
  boundedSieve_of_children class_16_14427 class_16_47195

private theorem class_16_30811 :
    boundedSieve 434 1000 8 16 30811 = true :=
  boundedSieve_of_children class_17_30811 class_17_96347

private theorem class_16_63579 :
    boundedSieve 434 1000 8 16 63579 = true :=
  boundedSieve_of_children class_17_63579 class_17_129115

private theorem class_15_30811 :
    boundedSieve 434 1000 9 15 30811 = true :=
  boundedSieve_of_children class_16_30811 class_16_63579

private theorem class_14_14427 :
    boundedSieve 434 1000 10 14 14427 = true :=
  boundedSieve_of_children class_15_14427 class_15_30811

private theorem class_13_6235 :
    boundedSieve 434 1000 11 13 6235 = true :=
  boundedSieve_of_children class_14_6235 class_14_14427

private theorem class_12_2139 :
    boundedSieve 434 1000 12 12 2139 = true :=
  boundedSieve_of_children class_13_2139 class_13_6235

private theorem class_11_91 :
    boundedSieve 434 1000 13 11 91 = true :=
  boundedSieve_of_children class_12_91 class_12_2139

private theorem class_16_33883 :
    boundedSieve 434 1000 8 16 33883 = true :=
  boundedSieve_of_children class_17_33883 class_17_99419

private theorem class_15_1115 :
    boundedSieve 434 1000 9 15 1115 = true :=
  boundedSieve_of_children class_16_1115 class_16_33883

private theorem class_14_1115 :
    boundedSieve 434 1000 10 14 1115 = true :=
  boundedSieve_of_children class_15_1115 class_15_17499

private theorem class_13_1115 :
    boundedSieve 434 1000 11 13 1115 = true :=
  boundedSieve_of_children class_14_1115 class_14_9307

private theorem class_16_5211 :
    boundedSieve 434 1000 8 16 5211 = true :=
  boundedSieve_of_children class_17_5211 class_17_70747

private theorem class_15_5211 :
    boundedSieve 434 1000 9 15 5211 = true :=
  boundedSieve_of_children class_16_5211 class_16_37979

private theorem class_14_5211 :
    boundedSieve 434 1000 10 14 5211 = true :=
  boundedSieve_of_children class_15_5211 class_15_21595

private theorem class_16_13403 :
    boundedSieve 434 1000 8 16 13403 = true :=
  boundedSieve_of_children class_17_13403 class_17_78939

private theorem class_16_46171 :
    boundedSieve 434 1000 8 16 46171 = true :=
  boundedSieve_of_children class_17_46171 class_17_111707

private theorem class_15_13403 :
    boundedSieve 434 1000 9 15 13403 = true :=
  boundedSieve_of_children class_16_13403 class_16_46171

private theorem class_16_29787 :
    boundedSieve 434 1000 8 16 29787 = true :=
  boundedSieve_of_children class_17_29787 class_17_95323

private theorem class_15_29787 :
    boundedSieve 434 1000 9 15 29787 = true :=
  boundedSieve_of_children class_16_29787 class_16_62555

private theorem class_14_13403 :
    boundedSieve 434 1000 10 14 13403 = true :=
  boundedSieve_of_children class_15_13403 class_15_29787

private theorem class_13_5211 :
    boundedSieve 434 1000 11 13 5211 = true :=
  boundedSieve_of_children class_14_5211 class_14_13403

private theorem class_12_1115 :
    boundedSieve 434 1000 12 12 1115 = true :=
  boundedSieve_of_children class_13_1115 class_13_5211

private theorem class_16_11355 :
    boundedSieve 434 1000 8 16 11355 = true :=
  boundedSieve_of_children class_17_11355 class_17_76891

private theorem class_15_11355 :
    boundedSieve 434 1000 9 15 11355 = true :=
  boundedSieve_of_children class_16_11355 class_16_44123

private theorem class_14_11355 :
    boundedSieve 434 1000 10 14 11355 = true :=
  boundedSieve_of_children class_15_11355 class_15_27739

private theorem class_13_3163 :
    boundedSieve 434 1000 11 13 3163 = true :=
  boundedSieve_of_children class_14_3163 class_14_11355

private theorem class_12_3163 :
    boundedSieve 434 1000 12 12 3163 = true :=
  boundedSieve_of_children class_13_3163 class_13_7259

private theorem class_11_1115 :
    boundedSieve 434 1000 13 11 1115 = true :=
  boundedSieve_of_children class_12_1115 class_12_3163

private theorem class_10_91 :
    boundedSieve 434 1000 14 10 91 = true :=
  boundedSieve_of_children class_11_91 class_11_1115

private theorem singleton_80 : kallFrom (boundedSieve 434 1000 14 10) 80 1 = true :=
  kallFrom_single class_10_80

private theorem singleton_81 : kallFrom (boundedSieve 434 1000 14 10) 81 1 = true :=
  kallFrom_single class_10_81

private theorem range_80_82 : kallFrom (boundedSieve 434 1000 14 10) 80 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_80 singleton_81

private theorem singleton_82 : kallFrom (boundedSieve 434 1000 14 10) 82 1 = true :=
  kallFrom_single class_10_82

private theorem singleton_83 : kallFrom (boundedSieve 434 1000 14 10) 83 1 = true :=
  kallFrom_single class_10_83

private theorem range_82_84 : kallFrom (boundedSieve 434 1000 14 10) 82 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_82 singleton_83

private theorem range_80_84 : kallFrom (boundedSieve 434 1000 14 10) 80 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_80_82 range_82_84

private theorem singleton_84 : kallFrom (boundedSieve 434 1000 14 10) 84 1 = true :=
  kallFrom_single class_10_84

private theorem singleton_85 : kallFrom (boundedSieve 434 1000 14 10) 85 1 = true :=
  kallFrom_single class_10_85

private theorem range_84_86 : kallFrom (boundedSieve 434 1000 14 10) 84 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_84 singleton_85

private theorem singleton_86 : kallFrom (boundedSieve 434 1000 14 10) 86 1 = true :=
  kallFrom_single class_10_86

private theorem singleton_87 : kallFrom (boundedSieve 434 1000 14 10) 87 1 = true :=
  kallFrom_single class_10_87

private theorem range_86_88 : kallFrom (boundedSieve 434 1000 14 10) 86 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_86 singleton_87

private theorem range_84_88 : kallFrom (boundedSieve 434 1000 14 10) 84 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_84_86 range_86_88

private theorem range_80_88 : kallFrom (boundedSieve 434 1000 14 10) 80 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_80_84 range_84_88

private theorem singleton_88 : kallFrom (boundedSieve 434 1000 14 10) 88 1 = true :=
  kallFrom_single class_10_88

private theorem singleton_89 : kallFrom (boundedSieve 434 1000 14 10) 89 1 = true :=
  kallFrom_single class_10_89

private theorem range_88_90 : kallFrom (boundedSieve 434 1000 14 10) 88 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_88 singleton_89

private theorem singleton_90 : kallFrom (boundedSieve 434 1000 14 10) 90 1 = true :=
  kallFrom_single class_10_90

private theorem singleton_91 : kallFrom (boundedSieve 434 1000 14 10) 91 1 = true :=
  kallFrom_single class_10_91

private theorem range_90_92 : kallFrom (boundedSieve 434 1000 14 10) 90 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_90 singleton_91

private theorem range_88_92 : kallFrom (boundedSieve 434 1000 14 10) 88 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_88_90 range_90_92

private theorem singleton_92 : kallFrom (boundedSieve 434 1000 14 10) 92 1 = true :=
  kallFrom_single class_10_92

private theorem singleton_93 : kallFrom (boundedSieve 434 1000 14 10) 93 1 = true :=
  kallFrom_single class_10_93

private theorem range_92_94 : kallFrom (boundedSieve 434 1000 14 10) 92 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_92 singleton_93

private theorem singleton_94 : kallFrom (boundedSieve 434 1000 14 10) 94 1 = true :=
  kallFrom_single class_10_94

private theorem singleton_95 : kallFrom (boundedSieve 434 1000 14 10) 95 1 = true :=
  kallFrom_single class_10_95

private theorem range_94_96 : kallFrom (boundedSieve 434 1000 14 10) 94 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_94 singleton_95

private theorem range_92_96 : kallFrom (boundedSieve 434 1000 14 10) 92 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_92_94 range_94_96

private theorem range_88_96 : kallFrom (boundedSieve 434 1000 14 10) 88 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_88_92 range_92_96

private theorem range_80_96 : kallFrom (boundedSieve 434 1000 14 10) 80 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_80_88 range_88_96

theorem block_80_96 : kallFrom (boundedSieve 434 1000 14 10) 80 16 = true := range_80_96

end Collatz.Certificate
