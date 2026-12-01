/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1112
public import LeanPool.Collatz.Certificate.Sieve.Replay1113
public import LeanPool.Collatz.Certificate.Sieve.Replay1114
public import LeanPool.Collatz.Certificate.Sieve.Replay1115
public import LeanPool.Collatz.Certificate.Sieve.Replay1116
public import LeanPool.Collatz.Certificate.Sieve.Replay1117
public import LeanPool.Collatz.Certificate.Sieve.Replay1118
public import LeanPool.Collatz.Certificate.Sieve.Replay1119
public import LeanPool.Collatz.Certificate.Sieve.Replay1120
public import LeanPool.Collatz.Certificate.Sieve.Replay1121
public import LeanPool.Collatz.Certificate.Sieve.Replay1122
public import LeanPool.Collatz.Certificate.Sieve.Replay1123
public import LeanPool.Collatz.Certificate.Sieve.Replay1124
public import LeanPool.Collatz.Certificate.Sieve.Replay1125
public import LeanPool.Collatz.Certificate.Sieve.Replay1126
public import LeanPool.Collatz.Certificate.Sieve.Replay1127
public import LeanPool.Collatz.Certificate.Sieve.Replay1128
public import LeanPool.Collatz.Certificate.Sieve.Replay1129
public import LeanPool.Collatz.Certificate.Sieve.Replay1130
public import LeanPool.Collatz.Certificate.Sieve.Replay1131
public import LeanPool.Collatz.Certificate.Sieve.Replay1132
public import LeanPool.Collatz.Certificate.Sieve.Replay1133
public import LeanPool.Collatz.Certificate.Sieve.Replay1134
public import LeanPool.Collatz.Certificate.Sieve.Replay1135
public import LeanPool.Collatz.Certificate.Sieve.Replay1136
public import LeanPool.Collatz.Certificate.Sieve.Replay1137
public import LeanPool.Collatz.Certificate.Sieve.Replay1138
public import LeanPool.Collatz.Certificate.Sieve.Replay1139
public import LeanPool.Collatz.Certificate.Sieve.Replay1140
public import LeanPool.Collatz.Certificate.Sieve.Replay1141
public import LeanPool.Collatz.Certificate.Sieve.Replay1142
public import LeanPool.Collatz.Certificate.Sieve.Replay1143
public import LeanPool.Collatz.Certificate.Sieve.Replay1144
public import LeanPool.Collatz.Certificate.Sieve.Replay1145
public import LeanPool.Collatz.Certificate.Sieve.Replay1146
public import LeanPool.Collatz.Certificate.Sieve.Replay1147
public import LeanPool.Collatz.Certificate.Sieve.Replay1148
public import LeanPool.Collatz.Certificate.Sieve.Replay1149
public import LeanPool.Collatz.Certificate.Sieve.Replay1150
public import LeanPool.Collatz.Certificate.Sieve.Replay1151
public import LeanPool.Collatz.Certificate.Sieve.Replay1152
public import LeanPool.Collatz.Certificate.Sieve.Replay1153
public import LeanPool.Collatz.Certificate.Sieve.Replay1154
public import LeanPool.Collatz.Certificate.Sieve.Replay1155
public import LeanPool.Collatz.Certificate.Sieve.Replay1156
public import LeanPool.Collatz.Certificate.Sieve.Replay1157

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_57823 :
    boundedSieve 434 1000 8 16 57823 = true :=
  boundedSieve_of_children class_17_57823 class_17_123359

private theorem class_15_25055 :
    boundedSieve 434 1000 9 15 25055 = true :=
  boundedSieve_of_children class_16_25055 class_16_57823

private theorem class_14_8671 :
    boundedSieve 434 1000 10 14 8671 = true :=
  boundedSieve_of_children class_15_8671 class_15_25055

private theorem class_13_479 :
    boundedSieve 434 1000 11 13 479 = true :=
  boundedSieve_of_children class_14_479 class_14_8671

private theorem class_16_4575 :
    boundedSieve 434 1000 8 16 4575 = true :=
  boundedSieve_of_children class_17_4575 class_17_70111

private theorem class_16_37343 :
    boundedSieve 434 1000 8 16 37343 = true :=
  boundedSieve_of_children class_17_37343 class_17_102879

private theorem class_15_4575 :
    boundedSieve 434 1000 9 15 4575 = true :=
  boundedSieve_of_children class_16_4575 class_16_37343

private theorem class_16_53727 :
    boundedSieve 434 1000 8 16 53727 = true :=
  boundedSieve_of_children class_17_53727 class_17_119263

private theorem class_15_20959 :
    boundedSieve 434 1000 9 15 20959 = true :=
  boundedSieve_of_children class_16_20959 class_16_53727

private theorem class_14_4575 :
    boundedSieve 434 1000 10 14 4575 = true :=
  boundedSieve_of_children class_15_4575 class_15_20959

private theorem class_16_29151 :
    boundedSieve 434 1000 8 16 29151 = true :=
  boundedSieve_of_children class_17_29151 class_17_94687

private theorem class_15_29151 :
    boundedSieve 434 1000 9 15 29151 = true :=
  boundedSieve_of_children class_16_29151 class_16_61919

private theorem class_14_12767 :
    boundedSieve 434 1000 10 14 12767 = true :=
  boundedSieve_of_children class_15_12767 class_15_29151

private theorem class_13_4575 :
    boundedSieve 434 1000 11 13 4575 = true :=
  boundedSieve_of_children class_14_4575 class_14_12767

private theorem class_12_479 :
    boundedSieve 434 1000 12 12 479 = true :=
  boundedSieve_of_children class_13_479 class_13_4575

private theorem class_16_2527 :
    boundedSieve 434 1000 8 16 2527 = true :=
  boundedSieve_of_children class_17_2527 class_17_68063

private theorem class_16_35295 :
    boundedSieve 434 1000 8 16 35295 = true :=
  boundedSieve_of_children class_17_35295 class_17_100831

private theorem class_15_2527 :
    boundedSieve 434 1000 9 15 2527 = true :=
  boundedSieve_of_children class_16_2527 class_16_35295

private theorem class_16_51679 :
    boundedSieve 434 1000 8 16 51679 = true :=
  boundedSieve_of_children class_17_51679 class_17_117215

private theorem class_15_18911 :
    boundedSieve 434 1000 9 15 18911 = true :=
  boundedSieve_of_children class_16_18911 class_16_51679

private theorem class_14_2527 :
    boundedSieve 434 1000 10 14 2527 = true :=
  boundedSieve_of_children class_15_2527 class_15_18911

private theorem class_16_10719 :
    boundedSieve 434 1000 8 16 10719 = true :=
  boundedSieve_of_children class_17_10719 class_17_76255

private theorem class_16_43487 :
    boundedSieve 434 1000 8 16 43487 = true :=
  boundedSieve_of_children class_17_43487 class_17_109023

private theorem class_15_10719 :
    boundedSieve 434 1000 9 15 10719 = true :=
  boundedSieve_of_children class_16_10719 class_16_43487

private theorem class_16_27103 :
    boundedSieve 434 1000 8 16 27103 = true :=
  boundedSieve_of_children class_17_27103 class_17_92639

private theorem class_16_59871 :
    boundedSieve 434 1000 8 16 59871 = true :=
  boundedSieve_of_children class_17_59871 class_17_125407

private theorem class_15_27103 :
    boundedSieve 434 1000 9 15 27103 = true :=
  boundedSieve_of_children class_16_27103 class_16_59871

private theorem class_14_10719 :
    boundedSieve 434 1000 10 14 10719 = true :=
  boundedSieve_of_children class_15_10719 class_15_27103

private theorem class_13_2527 :
    boundedSieve 434 1000 11 13 2527 = true :=
  boundedSieve_of_children class_14_2527 class_14_10719

private theorem class_16_39391 :
    boundedSieve 434 1000 8 16 39391 = true :=
  boundedSieve_of_children class_17_39391 class_17_104927

private theorem class_15_6623 :
    boundedSieve 434 1000 9 15 6623 = true :=
  boundedSieve_of_children class_16_6623 class_16_39391

private theorem class_16_23007 :
    boundedSieve 434 1000 8 16 23007 = true :=
  boundedSieve_of_children class_17_23007 class_17_88543

private theorem class_16_55775 :
    boundedSieve 434 1000 8 16 55775 = true :=
  boundedSieve_of_children class_17_55775 class_17_121311

private theorem class_15_23007 :
    boundedSieve 434 1000 9 15 23007 = true :=
  boundedSieve_of_children class_16_23007 class_16_55775

private theorem class_14_6623 :
    boundedSieve 434 1000 10 14 6623 = true :=
  boundedSieve_of_children class_15_6623 class_15_23007

private theorem class_16_14815 :
    boundedSieve 434 1000 8 16 14815 = true :=
  boundedSieve_of_children class_17_14815 class_17_80351

private theorem class_15_14815 :
    boundedSieve 434 1000 9 15 14815 = true :=
  boundedSieve_of_children class_16_14815 class_16_47583

private theorem class_14_14815 :
    boundedSieve 434 1000 10 14 14815 = true :=
  boundedSieve_of_children class_15_14815 class_15_31199

private theorem class_13_6623 :
    boundedSieve 434 1000 11 13 6623 = true :=
  boundedSieve_of_children class_14_6623 class_14_14815

private theorem class_12_2527 :
    boundedSieve 434 1000 12 12 2527 = true :=
  boundedSieve_of_children class_13_2527 class_13_6623

private theorem class_11_479 :
    boundedSieve 434 1000 13 11 479 = true :=
  boundedSieve_of_children class_12_479 class_12_2527

private theorem class_16_17887 :
    boundedSieve 434 1000 8 16 17887 = true :=
  boundedSieve_of_children class_17_17887 class_17_83423

private theorem class_15_17887 :
    boundedSieve 434 1000 9 15 17887 = true :=
  boundedSieve_of_children class_16_17887 class_16_50655

private theorem class_14_1503 :
    boundedSieve 434 1000 10 14 1503 = true :=
  boundedSieve_of_children class_15_1503 class_15_17887

private theorem class_16_42463 :
    boundedSieve 434 1000 8 16 42463 = true :=
  boundedSieve_of_children class_17_42463 class_17_107999

private theorem class_15_9695 :
    boundedSieve 434 1000 9 15 9695 = true :=
  boundedSieve_of_children class_16_9695 class_16_42463

private theorem class_16_26079 :
    boundedSieve 434 1000 8 16 26079 = true :=
  boundedSieve_of_children class_17_26079 class_17_91615

private theorem class_16_58847 :
    boundedSieve 434 1000 8 16 58847 = true :=
  boundedSieve_of_children class_17_58847 class_17_124383

private theorem class_15_26079 :
    boundedSieve 434 1000 9 15 26079 = true :=
  boundedSieve_of_children class_16_26079 class_16_58847

private theorem class_14_9695 :
    boundedSieve 434 1000 10 14 9695 = true :=
  boundedSieve_of_children class_15_9695 class_15_26079

private theorem class_13_1503 :
    boundedSieve 434 1000 11 13 1503 = true :=
  boundedSieve_of_children class_14_1503 class_14_9695

private theorem class_16_46559 :
    boundedSieve 434 1000 8 16 46559 = true :=
  boundedSieve_of_children class_17_46559 class_17_112095

private theorem class_15_13791 :
    boundedSieve 434 1000 9 15 13791 = true :=
  boundedSieve_of_children class_16_13791 class_16_46559

private theorem class_14_13791 :
    boundedSieve 434 1000 10 14 13791 = true :=
  boundedSieve_of_children class_15_13791 class_15_30175

private theorem class_13_5599 :
    boundedSieve 434 1000 11 13 5599 = true :=
  boundedSieve_of_children class_14_5599 class_14_13791

private theorem class_12_1503 :
    boundedSieve 434 1000 12 12 1503 = true :=
  boundedSieve_of_children class_13_1503 class_13_5599

private theorem class_16_24031 :
    boundedSieve 434 1000 8 16 24031 = true :=
  boundedSieve_of_children class_17_24031 class_17_89567

private theorem class_15_24031 :
    boundedSieve 434 1000 9 15 24031 = true :=
  boundedSieve_of_children class_16_24031 class_16_56799

private theorem class_14_7647 :
    boundedSieve 434 1000 10 14 7647 = true :=
  boundedSieve_of_children class_15_7647 class_15_24031

private theorem class_13_7647 :
    boundedSieve 434 1000 11 13 7647 = true :=
  boundedSieve_of_children class_14_7647 class_14_15839

private theorem class_12_3551 :
    boundedSieve 434 1000 12 12 3551 = true :=
  boundedSieve_of_children class_13_3551 class_13_7647

private theorem class_11_1503 :
    boundedSieve 434 1000 13 11 1503 = true :=
  boundedSieve_of_children class_12_1503 class_12_3551

private theorem class_10_479 :
    boundedSieve 434 1000 14 10 479 = true :=
  boundedSieve_of_children class_11_479 class_11_1503

private theorem singleton_464 : kallFrom (boundedSieve 434 1000 14 10) 464 1 = true :=
  kallFrom_single class_10_464

private theorem singleton_465 : kallFrom (boundedSieve 434 1000 14 10) 465 1 = true :=
  kallFrom_single class_10_465

private theorem range_464_466 : kallFrom (boundedSieve 434 1000 14 10) 464 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_464 singleton_465

private theorem singleton_466 : kallFrom (boundedSieve 434 1000 14 10) 466 1 = true :=
  kallFrom_single class_10_466

private theorem singleton_467 : kallFrom (boundedSieve 434 1000 14 10) 467 1 = true :=
  kallFrom_single class_10_467

private theorem range_466_468 : kallFrom (boundedSieve 434 1000 14 10) 466 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_466 singleton_467

private theorem range_464_468 : kallFrom (boundedSieve 434 1000 14 10) 464 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_464_466 range_466_468

private theorem singleton_468 : kallFrom (boundedSieve 434 1000 14 10) 468 1 = true :=
  kallFrom_single class_10_468

private theorem singleton_469 : kallFrom (boundedSieve 434 1000 14 10) 469 1 = true :=
  kallFrom_single class_10_469

private theorem range_468_470 : kallFrom (boundedSieve 434 1000 14 10) 468 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_468 singleton_469

private theorem singleton_470 : kallFrom (boundedSieve 434 1000 14 10) 470 1 = true :=
  kallFrom_single class_10_470

private theorem singleton_471 : kallFrom (boundedSieve 434 1000 14 10) 471 1 = true :=
  kallFrom_single class_10_471

private theorem range_470_472 : kallFrom (boundedSieve 434 1000 14 10) 470 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_470 singleton_471

private theorem range_468_472 : kallFrom (boundedSieve 434 1000 14 10) 468 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_468_470 range_470_472

private theorem range_464_472 : kallFrom (boundedSieve 434 1000 14 10) 464 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_464_468 range_468_472

private theorem singleton_472 : kallFrom (boundedSieve 434 1000 14 10) 472 1 = true :=
  kallFrom_single class_10_472

private theorem singleton_473 : kallFrom (boundedSieve 434 1000 14 10) 473 1 = true :=
  kallFrom_single class_10_473

private theorem range_472_474 : kallFrom (boundedSieve 434 1000 14 10) 472 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_472 singleton_473

private theorem singleton_474 : kallFrom (boundedSieve 434 1000 14 10) 474 1 = true :=
  kallFrom_single class_10_474

private theorem singleton_475 : kallFrom (boundedSieve 434 1000 14 10) 475 1 = true :=
  kallFrom_single class_10_475

private theorem range_474_476 : kallFrom (boundedSieve 434 1000 14 10) 474 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_474 singleton_475

private theorem range_472_476 : kallFrom (boundedSieve 434 1000 14 10) 472 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_472_474 range_474_476

private theorem singleton_476 : kallFrom (boundedSieve 434 1000 14 10) 476 1 = true :=
  kallFrom_single class_10_476

private theorem singleton_477 : kallFrom (boundedSieve 434 1000 14 10) 477 1 = true :=
  kallFrom_single class_10_477

private theorem range_476_478 : kallFrom (boundedSieve 434 1000 14 10) 476 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_476 singleton_477

private theorem singleton_478 : kallFrom (boundedSieve 434 1000 14 10) 478 1 = true :=
  kallFrom_single class_10_478

private theorem singleton_479 : kallFrom (boundedSieve 434 1000 14 10) 479 1 = true :=
  kallFrom_single class_10_479

private theorem range_478_480 : kallFrom (boundedSieve 434 1000 14 10) 478 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_478 singleton_479

private theorem range_476_480 : kallFrom (boundedSieve 434 1000 14 10) 476 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_476_478 range_478_480

private theorem range_472_480 : kallFrom (boundedSieve 434 1000 14 10) 472 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_472_476 range_476_480

private theorem range_464_480 : kallFrom (boundedSieve 434 1000 14 10) 464 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_464_472 range_472_480

theorem block_464_480 : kallFrom (boundedSieve 434 1000 14 10) 464 16 = true := range_464_480

end Collatz.Certificate
