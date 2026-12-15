/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0287
public import LeanPool.Collatz.Certificate.Sieve.Replay0288
public import LeanPool.Collatz.Certificate.Sieve.Replay0289
public import LeanPool.Collatz.Certificate.Sieve.Replay0290
public import LeanPool.Collatz.Certificate.Sieve.Replay0291
public import LeanPool.Collatz.Certificate.Sieve.Replay0292
public import LeanPool.Collatz.Certificate.Sieve.Replay0293
public import LeanPool.Collatz.Certificate.Sieve.Replay0294
public import LeanPool.Collatz.Certificate.Sieve.Replay0295
public import LeanPool.Collatz.Certificate.Sieve.Replay0296
public import LeanPool.Collatz.Certificate.Sieve.Replay0297
public import LeanPool.Collatz.Certificate.Sieve.Replay0298
public import LeanPool.Collatz.Certificate.Sieve.Replay0299
public import LeanPool.Collatz.Certificate.Sieve.Replay0300
public import LeanPool.Collatz.Certificate.Sieve.Replay0301
public import LeanPool.Collatz.Certificate.Sieve.Replay0302
public import LeanPool.Collatz.Certificate.Sieve.Replay0303
public import LeanPool.Collatz.Certificate.Sieve.Replay0304
public import LeanPool.Collatz.Certificate.Sieve.Replay0305
public import LeanPool.Collatz.Certificate.Sieve.Replay0306
public import LeanPool.Collatz.Certificate.Sieve.Replay0307
public import LeanPool.Collatz.Certificate.Sieve.Replay0308
public import LeanPool.Collatz.Certificate.Sieve.Replay0309
public import LeanPool.Collatz.Certificate.Sieve.Replay0310
public import LeanPool.Collatz.Certificate.Sieve.Replay0311
public import LeanPool.Collatz.Certificate.Sieve.Replay0312
public import LeanPool.Collatz.Certificate.Sieve.Replay0313
public import LeanPool.Collatz.Certificate.Sieve.Replay0314
public import LeanPool.Collatz.Certificate.Sieve.Replay0315
public import LeanPool.Collatz.Certificate.Sieve.Replay0316
public import LeanPool.Collatz.Certificate.Sieve.Replay0317
public import LeanPool.Collatz.Certificate.Sieve.Replay0318
public import LeanPool.Collatz.Certificate.Sieve.Replay0319
public import LeanPool.Collatz.Certificate.Sieve.Replay0320
public import LeanPool.Collatz.Certificate.Sieve.Replay0321
public import LeanPool.Collatz.Certificate.Sieve.Replay0322
public import LeanPool.Collatz.Certificate.Sieve.Replay0323
public import LeanPool.Collatz.Certificate.Sieve.Replay0324
public import LeanPool.Collatz.Certificate.Sieve.Replay0325
public import LeanPool.Collatz.Certificate.Sieve.Replay0326
public import LeanPool.Collatz.Certificate.Sieve.Replay0327
public import LeanPool.Collatz.Certificate.Sieve.Replay0328
public import LeanPool.Collatz.Certificate.Sieve.Replay0329
public import LeanPool.Collatz.Certificate.Sieve.Replay0330
public import LeanPool.Collatz.Certificate.Sieve.Replay0331

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_8319 :
    boundedSieve 434 1000 8 16 8319 = true :=
  boundedSieve_of_children class_17_8319 class_17_73855

private theorem class_15_8319 :
    boundedSieve 434 1000 9 15 8319 = true :=
  boundedSieve_of_children class_16_8319 class_16_41087

private theorem class_14_8319 :
    boundedSieve 434 1000 10 14 8319 = true :=
  boundedSieve_of_children class_15_8319 class_15_24703

private theorem class_13_127 :
    boundedSieve 434 1000 11 13 127 = true :=
  boundedSieve_of_children class_14_127 class_14_8319

private theorem class_12_127 :
    boundedSieve 434 1000 12 12 127 = true :=
  boundedSieve_of_children class_13_127 class_13_4223

private theorem class_16_2175 :
    boundedSieve 434 1000 8 16 2175 = true :=
  boundedSieve_of_children class_17_2175 class_17_67711

private theorem class_15_2175 :
    boundedSieve 434 1000 9 15 2175 = true :=
  boundedSieve_of_children class_16_2175 class_16_34943

private theorem class_14_2175 :
    boundedSieve 434 1000 10 14 2175 = true :=
  boundedSieve_of_children class_15_2175 class_15_18559

private theorem class_16_10367 :
    boundedSieve 434 1000 8 16 10367 = true :=
  boundedSieve_of_children class_17_10367 class_17_75903

private theorem class_16_43135 :
    boundedSieve 434 1000 8 16 43135 = true :=
  boundedSieve_of_children class_17_43135 class_17_108671

private theorem class_15_10367 :
    boundedSieve 434 1000 9 15 10367 = true :=
  boundedSieve_of_children class_16_10367 class_16_43135

private theorem class_16_26751 :
    boundedSieve 434 1000 8 16 26751 = true :=
  boundedSieve_of_children class_17_26751 class_17_92287

private theorem class_15_26751 :
    boundedSieve 434 1000 9 15 26751 = true :=
  boundedSieve_of_children class_16_26751 class_16_59519

private theorem class_14_10367 :
    boundedSieve 434 1000 10 14 10367 = true :=
  boundedSieve_of_children class_15_10367 class_15_26751

private theorem class_13_2175 :
    boundedSieve 434 1000 11 13 2175 = true :=
  boundedSieve_of_children class_14_2175 class_14_10367

private theorem class_16_30847 :
    boundedSieve 434 1000 8 16 30847 = true :=
  boundedSieve_of_children class_17_30847 class_17_96383

private theorem class_15_30847 :
    boundedSieve 434 1000 9 15 30847 = true :=
  boundedSieve_of_children class_16_30847 class_16_63615

private theorem class_14_14463 :
    boundedSieve 434 1000 10 14 14463 = true :=
  boundedSieve_of_children class_15_14463 class_15_30847

private theorem class_13_6271 :
    boundedSieve 434 1000 11 13 6271 = true :=
  boundedSieve_of_children class_14_6271 class_14_14463

private theorem class_12_2175 :
    boundedSieve 434 1000 12 12 2175 = true :=
  boundedSieve_of_children class_13_2175 class_13_6271

private theorem class_11_127 :
    boundedSieve 434 1000 13 11 127 = true :=
  boundedSieve_of_children class_12_127 class_12_2175

private theorem class_16_42111 :
    boundedSieve 434 1000 8 16 42111 = true :=
  boundedSieve_of_children class_17_42111 class_17_107647

private theorem class_15_9343 :
    boundedSieve 434 1000 9 15 9343 = true :=
  boundedSieve_of_children class_16_9343 class_16_42111

private theorem class_14_9343 :
    boundedSieve 434 1000 10 14 9343 = true :=
  boundedSieve_of_children class_15_9343 class_15_25727

private theorem class_13_1151 :
    boundedSieve 434 1000 11 13 1151 = true :=
  boundedSieve_of_children class_14_1151 class_14_9343

private theorem class_16_38015 :
    boundedSieve 434 1000 8 16 38015 = true :=
  boundedSieve_of_children class_17_38015 class_17_103551

private theorem class_15_5247 :
    boundedSieve 434 1000 9 15 5247 = true :=
  boundedSieve_of_children class_16_5247 class_16_38015

private theorem class_16_21631 :
    boundedSieve 434 1000 8 16 21631 = true :=
  boundedSieve_of_children class_17_21631 class_17_87167

private theorem class_16_54399 :
    boundedSieve 434 1000 8 16 54399 = true :=
  boundedSieve_of_children class_17_54399 class_17_119935

private theorem class_15_21631 :
    boundedSieve 434 1000 9 15 21631 = true :=
  boundedSieve_of_children class_16_21631 class_16_54399

private theorem class_14_5247 :
    boundedSieve 434 1000 10 14 5247 = true :=
  boundedSieve_of_children class_15_5247 class_15_21631

private theorem class_16_13439 :
    boundedSieve 434 1000 8 16 13439 = true :=
  boundedSieve_of_children class_17_13439 class_17_78975

private theorem class_15_13439 :
    boundedSieve 434 1000 9 15 13439 = true :=
  boundedSieve_of_children class_16_13439 class_16_46207

private theorem class_14_13439 :
    boundedSieve 434 1000 10 14 13439 = true :=
  boundedSieve_of_children class_15_13439 class_15_29823

private theorem class_13_5247 :
    boundedSieve 434 1000 11 13 5247 = true :=
  boundedSieve_of_children class_14_5247 class_14_13439

private theorem class_12_1151 :
    boundedSieve 434 1000 12 12 1151 = true :=
  boundedSieve_of_children class_13_1151 class_13_5247

private theorem class_16_35967 :
    boundedSieve 434 1000 8 16 35967 = true :=
  boundedSieve_of_children class_17_35967 class_17_101503

private theorem class_15_3199 :
    boundedSieve 434 1000 9 15 3199 = true :=
  boundedSieve_of_children class_16_3199 class_16_35967

private theorem class_16_19583 :
    boundedSieve 434 1000 8 16 19583 = true :=
  boundedSieve_of_children class_17_19583 class_17_85119

private theorem class_16_52351 :
    boundedSieve 434 1000 8 16 52351 = true :=
  boundedSieve_of_children class_17_52351 class_17_117887

private theorem class_15_19583 :
    boundedSieve 434 1000 9 15 19583 = true :=
  boundedSieve_of_children class_16_19583 class_16_52351

private theorem class_14_3199 :
    boundedSieve 434 1000 10 14 3199 = true :=
  boundedSieve_of_children class_15_3199 class_15_19583

private theorem class_16_11391 :
    boundedSieve 434 1000 8 16 11391 = true :=
  boundedSieve_of_children class_17_11391 class_17_76927

private theorem class_16_44159 :
    boundedSieve 434 1000 8 16 44159 = true :=
  boundedSieve_of_children class_17_44159 class_17_109695

private theorem class_15_11391 :
    boundedSieve 434 1000 9 15 11391 = true :=
  boundedSieve_of_children class_16_11391 class_16_44159

private theorem class_16_27775 :
    boundedSieve 434 1000 8 16 27775 = true :=
  boundedSieve_of_children class_17_27775 class_17_93311

private theorem class_16_60543 :
    boundedSieve 434 1000 8 16 60543 = true :=
  boundedSieve_of_children class_17_60543 class_17_126079

private theorem class_15_27775 :
    boundedSieve 434 1000 9 15 27775 = true :=
  boundedSieve_of_children class_16_27775 class_16_60543

private theorem class_14_11391 :
    boundedSieve 434 1000 10 14 11391 = true :=
  boundedSieve_of_children class_15_11391 class_15_27775

private theorem class_13_3199 :
    boundedSieve 434 1000 11 13 3199 = true :=
  boundedSieve_of_children class_14_3199 class_14_11391

private theorem class_16_7295 :
    boundedSieve 434 1000 8 16 7295 = true :=
  boundedSieve_of_children class_17_7295 class_17_72831

private theorem class_16_40063 :
    boundedSieve 434 1000 8 16 40063 = true :=
  boundedSieve_of_children class_17_40063 class_17_105599

private theorem class_15_7295 :
    boundedSieve 434 1000 9 15 7295 = true :=
  boundedSieve_of_children class_16_7295 class_16_40063

private theorem class_16_23679 :
    boundedSieve 434 1000 8 16 23679 = true :=
  boundedSieve_of_children class_17_23679 class_17_89215

private theorem class_15_23679 :
    boundedSieve 434 1000 9 15 23679 = true :=
  boundedSieve_of_children class_16_23679 class_16_56447

private theorem class_14_7295 :
    boundedSieve 434 1000 10 14 7295 = true :=
  boundedSieve_of_children class_15_7295 class_15_23679

private theorem class_16_64639 :
    boundedSieve 434 1000 8 16 64639 = true :=
  boundedSieve_of_children class_17_64639 class_17_130175

private theorem class_15_31871 :
    boundedSieve 434 1000 9 15 31871 = true :=
  boundedSieve_of_children class_16_31871 class_16_64639

private theorem class_14_15487 :
    boundedSieve 434 1000 10 14 15487 = true :=
  boundedSieve_of_children class_15_15487 class_15_31871

private theorem class_13_7295 :
    boundedSieve 434 1000 11 13 7295 = true :=
  boundedSieve_of_children class_14_7295 class_14_15487

private theorem class_12_3199 :
    boundedSieve 434 1000 12 12 3199 = true :=
  boundedSieve_of_children class_13_3199 class_13_7295

private theorem class_11_1151 :
    boundedSieve 434 1000 13 11 1151 = true :=
  boundedSieve_of_children class_12_1151 class_12_3199

private theorem class_10_127 :
    boundedSieve 434 1000 14 10 127 = true :=
  boundedSieve_of_children class_11_127 class_11_1151

private theorem singleton_112 : kallFrom (boundedSieve 434 1000 14 10) 112 1 = true :=
  kallFrom_single class_10_112

private theorem singleton_113 : kallFrom (boundedSieve 434 1000 14 10) 113 1 = true :=
  kallFrom_single class_10_113

private theorem range_112_114 : kallFrom (boundedSieve 434 1000 14 10) 112 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_112 singleton_113

private theorem singleton_114 : kallFrom (boundedSieve 434 1000 14 10) 114 1 = true :=
  kallFrom_single class_10_114

private theorem singleton_115 : kallFrom (boundedSieve 434 1000 14 10) 115 1 = true :=
  kallFrom_single class_10_115

private theorem range_114_116 : kallFrom (boundedSieve 434 1000 14 10) 114 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_114 singleton_115

private theorem range_112_116 : kallFrom (boundedSieve 434 1000 14 10) 112 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_112_114 range_114_116

private theorem singleton_116 : kallFrom (boundedSieve 434 1000 14 10) 116 1 = true :=
  kallFrom_single class_10_116

private theorem singleton_117 : kallFrom (boundedSieve 434 1000 14 10) 117 1 = true :=
  kallFrom_single class_10_117

private theorem range_116_118 : kallFrom (boundedSieve 434 1000 14 10) 116 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_116 singleton_117

private theorem singleton_118 : kallFrom (boundedSieve 434 1000 14 10) 118 1 = true :=
  kallFrom_single class_10_118

private theorem singleton_119 : kallFrom (boundedSieve 434 1000 14 10) 119 1 = true :=
  kallFrom_single class_10_119

private theorem range_118_120 : kallFrom (boundedSieve 434 1000 14 10) 118 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_118 singleton_119

private theorem range_116_120 : kallFrom (boundedSieve 434 1000 14 10) 116 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_116_118 range_118_120

private theorem range_112_120 : kallFrom (boundedSieve 434 1000 14 10) 112 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_112_116 range_116_120

private theorem singleton_120 : kallFrom (boundedSieve 434 1000 14 10) 120 1 = true :=
  kallFrom_single class_10_120

private theorem singleton_121 : kallFrom (boundedSieve 434 1000 14 10) 121 1 = true :=
  kallFrom_single class_10_121

private theorem range_120_122 : kallFrom (boundedSieve 434 1000 14 10) 120 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_120 singleton_121

private theorem singleton_122 : kallFrom (boundedSieve 434 1000 14 10) 122 1 = true :=
  kallFrom_single class_10_122

private theorem singleton_123 : kallFrom (boundedSieve 434 1000 14 10) 123 1 = true :=
  kallFrom_single class_10_123

private theorem range_122_124 : kallFrom (boundedSieve 434 1000 14 10) 122 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_122 singleton_123

private theorem range_120_124 : kallFrom (boundedSieve 434 1000 14 10) 120 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_120_122 range_122_124

private theorem singleton_124 : kallFrom (boundedSieve 434 1000 14 10) 124 1 = true :=
  kallFrom_single class_10_124

private theorem singleton_125 : kallFrom (boundedSieve 434 1000 14 10) 125 1 = true :=
  kallFrom_single class_10_125

private theorem range_124_126 : kallFrom (boundedSieve 434 1000 14 10) 124 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_124 singleton_125

private theorem singleton_126 : kallFrom (boundedSieve 434 1000 14 10) 126 1 = true :=
  kallFrom_single class_10_126

private theorem singleton_127 : kallFrom (boundedSieve 434 1000 14 10) 127 1 = true :=
  kallFrom_single class_10_127

private theorem range_126_128 : kallFrom (boundedSieve 434 1000 14 10) 126 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_126 singleton_127

private theorem range_124_128 : kallFrom (boundedSieve 434 1000 14 10) 124 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_124_126 range_126_128

private theorem range_120_128 : kallFrom (boundedSieve 434 1000 14 10) 120 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_120_124 range_124_128

private theorem range_112_128 : kallFrom (boundedSieve 434 1000 14 10) 112 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_112_120 range_120_128

theorem block_112_128 : kallFrom (boundedSieve 434 1000 14 10) 112 16 = true := range_112_128

end Collatz.Certificate
