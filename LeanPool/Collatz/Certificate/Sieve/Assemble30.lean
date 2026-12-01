/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1157
public import LeanPool.Collatz.Certificate.Sieve.Replay1158
public import LeanPool.Collatz.Certificate.Sieve.Replay1159
public import LeanPool.Collatz.Certificate.Sieve.Replay1160
public import LeanPool.Collatz.Certificate.Sieve.Replay1161
public import LeanPool.Collatz.Certificate.Sieve.Replay1162
public import LeanPool.Collatz.Certificate.Sieve.Replay1163
public import LeanPool.Collatz.Certificate.Sieve.Replay1164
public import LeanPool.Collatz.Certificate.Sieve.Replay1165
public import LeanPool.Collatz.Certificate.Sieve.Replay1166
public import LeanPool.Collatz.Certificate.Sieve.Replay1167
public import LeanPool.Collatz.Certificate.Sieve.Replay1168
public import LeanPool.Collatz.Certificate.Sieve.Replay1169
public import LeanPool.Collatz.Certificate.Sieve.Replay1170
public import LeanPool.Collatz.Certificate.Sieve.Replay1171
public import LeanPool.Collatz.Certificate.Sieve.Replay1172
public import LeanPool.Collatz.Certificate.Sieve.Replay1173
public import LeanPool.Collatz.Certificate.Sieve.Replay1174
public import LeanPool.Collatz.Certificate.Sieve.Replay1175
public import LeanPool.Collatz.Certificate.Sieve.Replay1176
public import LeanPool.Collatz.Certificate.Sieve.Replay1177
public import LeanPool.Collatz.Certificate.Sieve.Replay1178
public import LeanPool.Collatz.Certificate.Sieve.Replay1179
public import LeanPool.Collatz.Certificate.Sieve.Replay1180
public import LeanPool.Collatz.Certificate.Sieve.Replay1181
public import LeanPool.Collatz.Certificate.Sieve.Replay1182
public import LeanPool.Collatz.Certificate.Sieve.Replay1183
public import LeanPool.Collatz.Certificate.Sieve.Replay1184
public import LeanPool.Collatz.Certificate.Sieve.Replay1185
public import LeanPool.Collatz.Certificate.Sieve.Replay1186
public import LeanPool.Collatz.Certificate.Sieve.Replay1187
public import LeanPool.Collatz.Certificate.Sieve.Replay1188
public import LeanPool.Collatz.Certificate.Sieve.Replay1189
public import LeanPool.Collatz.Certificate.Sieve.Replay1190
public import LeanPool.Collatz.Certificate.Sieve.Replay1191
public import LeanPool.Collatz.Certificate.Sieve.Replay1192
public import LeanPool.Collatz.Certificate.Sieve.Replay1193
public import LeanPool.Collatz.Certificate.Sieve.Replay1194
public import LeanPool.Collatz.Certificate.Sieve.Replay1195
public import LeanPool.Collatz.Certificate.Sieve.Replay1196
public import LeanPool.Collatz.Certificate.Sieve.Replay1197
public import LeanPool.Collatz.Certificate.Sieve.Replay1198
public import LeanPool.Collatz.Certificate.Sieve.Replay1199
public import LeanPool.Collatz.Certificate.Sieve.Replay1200
public import LeanPool.Collatz.Certificate.Sieve.Replay1201
public import LeanPool.Collatz.Certificate.Sieve.Replay1202
public import LeanPool.Collatz.Certificate.Sieve.Replay1203
public import LeanPool.Collatz.Certificate.Sieve.Replay1204
public import LeanPool.Collatz.Certificate.Sieve.Replay1205
public import LeanPool.Collatz.Certificate.Sieve.Replay1206
public import LeanPool.Collatz.Certificate.Sieve.Replay1207
public import LeanPool.Collatz.Certificate.Sieve.Replay1208
public import LeanPool.Collatz.Certificate.Sieve.Replay1209
public import LeanPool.Collatz.Certificate.Sieve.Replay1210
public import LeanPool.Collatz.Certificate.Sieve.Replay1211
public import LeanPool.Collatz.Certificate.Sieve.Replay1212
public import LeanPool.Collatz.Certificate.Sieve.Replay1213
public import LeanPool.Collatz.Certificate.Sieve.Replay1214
public import LeanPool.Collatz.Certificate.Sieve.Replay1215
public import LeanPool.Collatz.Certificate.Sieve.Replay1216
public import LeanPool.Collatz.Certificate.Sieve.Replay1217
public import LeanPool.Collatz.Certificate.Sieve.Replay1218
public import LeanPool.Collatz.Certificate.Sieve.Replay1219
public import LeanPool.Collatz.Certificate.Sieve.Replay1220
public import LeanPool.Collatz.Certificate.Sieve.Replay1221

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_25063 :
    boundedSieve 434 1000 8 16 25063 = true :=
  boundedSieve_of_children class_17_25063 class_17_90599

private theorem class_15_25063 :
    boundedSieve 434 1000 9 15 25063 = true :=
  boundedSieve_of_children class_16_25063 class_16_57831

private theorem class_14_8679 :
    boundedSieve 434 1000 10 14 8679 = true :=
  boundedSieve_of_children class_15_8679 class_15_25063

private theorem class_13_487 :
    boundedSieve 434 1000 11 13 487 = true :=
  boundedSieve_of_children class_14_487 class_14_8679

private theorem class_16_4583 :
    boundedSieve 434 1000 8 16 4583 = true :=
  boundedSieve_of_children class_17_4583 class_17_70119

private theorem class_16_37351 :
    boundedSieve 434 1000 8 16 37351 = true :=
  boundedSieve_of_children class_17_37351 class_17_102887

private theorem class_15_4583 :
    boundedSieve 434 1000 9 15 4583 = true :=
  boundedSieve_of_children class_16_4583 class_16_37351

private theorem class_16_20967 :
    boundedSieve 434 1000 8 16 20967 = true :=
  boundedSieve_of_children class_17_20967 class_17_86503

private theorem class_15_20967 :
    boundedSieve 434 1000 9 15 20967 = true :=
  boundedSieve_of_children class_16_20967 class_16_53735

private theorem class_14_4583 :
    boundedSieve 434 1000 10 14 4583 = true :=
  boundedSieve_of_children class_15_4583 class_15_20967

private theorem class_16_61927 :
    boundedSieve 434 1000 8 16 61927 = true :=
  boundedSieve_of_children class_17_61927 class_17_127463

private theorem class_15_29159 :
    boundedSieve 434 1000 9 15 29159 = true :=
  boundedSieve_of_children class_16_29159 class_16_61927

private theorem class_14_12775 :
    boundedSieve 434 1000 10 14 12775 = true :=
  boundedSieve_of_children class_15_12775 class_15_29159

private theorem class_13_4583 :
    boundedSieve 434 1000 11 13 4583 = true :=
  boundedSieve_of_children class_14_4583 class_14_12775

private theorem class_12_487 :
    boundedSieve 434 1000 12 12 487 = true :=
  boundedSieve_of_children class_13_487 class_13_4583

private theorem class_16_2535 :
    boundedSieve 434 1000 8 16 2535 = true :=
  boundedSieve_of_children class_17_2535 class_17_68071

private theorem class_15_2535 :
    boundedSieve 434 1000 9 15 2535 = true :=
  boundedSieve_of_children class_16_2535 class_16_35303

private theorem class_14_2535 :
    boundedSieve 434 1000 10 14 2535 = true :=
  boundedSieve_of_children class_15_2535 class_15_18919

private theorem class_13_2535 :
    boundedSieve 434 1000 11 13 2535 = true :=
  boundedSieve_of_children class_14_2535 class_14_10727

private theorem class_12_2535 :
    boundedSieve 434 1000 12 12 2535 = true :=
  boundedSieve_of_children class_13_2535 class_13_6631

private theorem class_11_487 :
    boundedSieve 434 1000 13 11 487 = true :=
  boundedSieve_of_children class_12_487 class_12_2535

private theorem class_16_34279 :
    boundedSieve 434 1000 8 16 34279 = true :=
  boundedSieve_of_children class_17_34279 class_17_99815

private theorem class_15_1511 :
    boundedSieve 434 1000 9 15 1511 = true :=
  boundedSieve_of_children class_16_1511 class_16_34279

private theorem class_14_1511 :
    boundedSieve 434 1000 10 14 1511 = true :=
  boundedSieve_of_children class_15_1511 class_15_17895

private theorem class_13_1511 :
    boundedSieve 434 1000 11 13 1511 = true :=
  boundedSieve_of_children class_14_1511 class_14_9703

private theorem class_12_1511 :
    boundedSieve 434 1000 12 12 1511 = true :=
  boundedSieve_of_children class_13_1511 class_13_5607

private theorem class_11_1511 :
    boundedSieve 434 1000 13 11 1511 = true :=
  boundedSieve_of_children class_12_1511 class_12_3559

private theorem class_10_487 :
    boundedSieve 434 1000 14 10 487 = true :=
  boundedSieve_of_children class_11_487 class_11_1511

private theorem class_16_495 :
    boundedSieve 434 1000 8 16 495 = true :=
  boundedSieve_of_children class_17_495 class_17_66031

private theorem class_15_495 :
    boundedSieve 434 1000 9 15 495 = true :=
  boundedSieve_of_children class_16_495 class_16_33263

private theorem class_16_16879 :
    boundedSieve 434 1000 8 16 16879 = true :=
  boundedSieve_of_children class_17_16879 class_17_82415

private theorem class_16_49647 :
    boundedSieve 434 1000 8 16 49647 = true :=
  boundedSieve_of_children class_17_49647 class_17_115183

private theorem class_15_16879 :
    boundedSieve 434 1000 9 15 16879 = true :=
  boundedSieve_of_children class_16_16879 class_16_49647

private theorem class_14_495 :
    boundedSieve 434 1000 10 14 495 = true :=
  boundedSieve_of_children class_15_495 class_15_16879

private theorem class_16_41455 :
    boundedSieve 434 1000 8 16 41455 = true :=
  boundedSieve_of_children class_17_41455 class_17_106991

private theorem class_15_8687 :
    boundedSieve 434 1000 9 15 8687 = true :=
  boundedSieve_of_children class_16_8687 class_16_41455

private theorem class_14_8687 :
    boundedSieve 434 1000 10 14 8687 = true :=
  boundedSieve_of_children class_15_8687 class_15_25071

private theorem class_13_495 :
    boundedSieve 434 1000 11 13 495 = true :=
  boundedSieve_of_children class_14_495 class_14_8687

private theorem class_16_4591 :
    boundedSieve 434 1000 8 16 4591 = true :=
  boundedSieve_of_children class_17_4591 class_17_70127

private theorem class_16_37359 :
    boundedSieve 434 1000 8 16 37359 = true :=
  boundedSieve_of_children class_17_37359 class_17_102895

private theorem class_15_4591 :
    boundedSieve 434 1000 9 15 4591 = true :=
  boundedSieve_of_children class_16_4591 class_16_37359

private theorem class_16_20975 :
    boundedSieve 434 1000 8 16 20975 = true :=
  boundedSieve_of_children class_17_20975 class_17_86511

private theorem class_16_53743 :
    boundedSieve 434 1000 8 16 53743 = true :=
  boundedSieve_of_children class_17_53743 class_17_119279

private theorem class_15_20975 :
    boundedSieve 434 1000 9 15 20975 = true :=
  boundedSieve_of_children class_16_20975 class_16_53743

private theorem class_14_4591 :
    boundedSieve 434 1000 10 14 4591 = true :=
  boundedSieve_of_children class_15_4591 class_15_20975

private theorem class_16_12783 :
    boundedSieve 434 1000 8 16 12783 = true :=
  boundedSieve_of_children class_17_12783 class_17_78319

private theorem class_15_12783 :
    boundedSieve 434 1000 9 15 12783 = true :=
  boundedSieve_of_children class_16_12783 class_16_45551

private theorem class_16_29167 :
    boundedSieve 434 1000 8 16 29167 = true :=
  boundedSieve_of_children class_17_29167 class_17_94703

private theorem class_16_61935 :
    boundedSieve 434 1000 8 16 61935 = true :=
  boundedSieve_of_children class_17_61935 class_17_127471

private theorem class_15_29167 :
    boundedSieve 434 1000 9 15 29167 = true :=
  boundedSieve_of_children class_16_29167 class_16_61935

private theorem class_14_12783 :
    boundedSieve 434 1000 10 14 12783 = true :=
  boundedSieve_of_children class_15_12783 class_15_29167

private theorem class_13_4591 :
    boundedSieve 434 1000 11 13 4591 = true :=
  boundedSieve_of_children class_14_4591 class_14_12783

private theorem class_12_495 :
    boundedSieve 434 1000 12 12 495 = true :=
  boundedSieve_of_children class_13_495 class_13_4591

private theorem class_16_18927 :
    boundedSieve 434 1000 8 16 18927 = true :=
  boundedSieve_of_children class_17_18927 class_17_84463

private theorem class_15_18927 :
    boundedSieve 434 1000 9 15 18927 = true :=
  boundedSieve_of_children class_16_18927 class_16_51695

private theorem class_14_2543 :
    boundedSieve 434 1000 10 14 2543 = true :=
  boundedSieve_of_children class_15_2543 class_15_18927

private theorem class_13_2543 :
    boundedSieve 434 1000 11 13 2543 = true :=
  boundedSieve_of_children class_14_2543 class_14_10735

private theorem class_16_55791 :
    boundedSieve 434 1000 8 16 55791 = true :=
  boundedSieve_of_children class_17_55791 class_17_121327

private theorem class_15_23023 :
    boundedSieve 434 1000 9 15 23023 = true :=
  boundedSieve_of_children class_16_23023 class_16_55791

private theorem class_14_6639 :
    boundedSieve 434 1000 10 14 6639 = true :=
  boundedSieve_of_children class_15_6639 class_15_23023

private theorem class_16_14831 :
    boundedSieve 434 1000 8 16 14831 = true :=
  boundedSieve_of_children class_17_14831 class_17_80367

private theorem class_15_14831 :
    boundedSieve 434 1000 9 15 14831 = true :=
  boundedSieve_of_children class_16_14831 class_16_47599

private theorem class_16_31215 :
    boundedSieve 434 1000 8 16 31215 = true :=
  boundedSieve_of_children class_17_31215 class_17_96751

private theorem class_16_63983 :
    boundedSieve 434 1000 8 16 63983 = true :=
  boundedSieve_of_children class_17_63983 class_17_129519

private theorem class_15_31215 :
    boundedSieve 434 1000 9 15 31215 = true :=
  boundedSieve_of_children class_16_31215 class_16_63983

private theorem class_14_14831 :
    boundedSieve 434 1000 10 14 14831 = true :=
  boundedSieve_of_children class_15_14831 class_15_31215

private theorem class_13_6639 :
    boundedSieve 434 1000 11 13 6639 = true :=
  boundedSieve_of_children class_14_6639 class_14_14831

private theorem class_12_2543 :
    boundedSieve 434 1000 12 12 2543 = true :=
  boundedSieve_of_children class_13_2543 class_13_6639

private theorem class_11_495 :
    boundedSieve 434 1000 13 11 495 = true :=
  boundedSieve_of_children class_12_495 class_12_2543

private theorem class_16_50671 :
    boundedSieve 434 1000 8 16 50671 = true :=
  boundedSieve_of_children class_17_50671 class_17_116207

private theorem class_15_17903 :
    boundedSieve 434 1000 9 15 17903 = true :=
  boundedSieve_of_children class_16_17903 class_16_50671

private theorem class_14_1519 :
    boundedSieve 434 1000 10 14 1519 = true :=
  boundedSieve_of_children class_15_1519 class_15_17903

private theorem class_13_1519 :
    boundedSieve 434 1000 11 13 1519 = true :=
  boundedSieve_of_children class_14_1519 class_14_9711

private theorem class_12_1519 :
    boundedSieve 434 1000 12 12 1519 = true :=
  boundedSieve_of_children class_13_1519 class_13_5615

private theorem class_16_3567 :
    boundedSieve 434 1000 8 16 3567 = true :=
  boundedSieve_of_children class_17_3567 class_17_69103

private theorem class_15_3567 :
    boundedSieve 434 1000 9 15 3567 = true :=
  boundedSieve_of_children class_16_3567 class_16_36335

private theorem class_16_19951 :
    boundedSieve 434 1000 8 16 19951 = true :=
  boundedSieve_of_children class_17_19951 class_17_85487

private theorem class_16_52719 :
    boundedSieve 434 1000 8 16 52719 = true :=
  boundedSieve_of_children class_17_52719 class_17_118255

private theorem class_15_19951 :
    boundedSieve 434 1000 9 15 19951 = true :=
  boundedSieve_of_children class_16_19951 class_16_52719

private theorem class_14_3567 :
    boundedSieve 434 1000 10 14 3567 = true :=
  boundedSieve_of_children class_15_3567 class_15_19951

private theorem class_16_44527 :
    boundedSieve 434 1000 8 16 44527 = true :=
  boundedSieve_of_children class_17_44527 class_17_110063

private theorem class_15_11759 :
    boundedSieve 434 1000 9 15 11759 = true :=
  boundedSieve_of_children class_16_11759 class_16_44527

private theorem class_14_11759 :
    boundedSieve 434 1000 10 14 11759 = true :=
  boundedSieve_of_children class_15_11759 class_15_28143

private theorem class_13_3567 :
    boundedSieve 434 1000 11 13 3567 = true :=
  boundedSieve_of_children class_14_3567 class_14_11759

private theorem class_16_7663 :
    boundedSieve 434 1000 8 16 7663 = true :=
  boundedSieve_of_children class_17_7663 class_17_73199

private theorem class_15_7663 :
    boundedSieve 434 1000 9 15 7663 = true :=
  boundedSieve_of_children class_16_7663 class_16_40431

private theorem class_14_7663 :
    boundedSieve 434 1000 10 14 7663 = true :=
  boundedSieve_of_children class_15_7663 class_15_24047

private theorem class_13_7663 :
    boundedSieve 434 1000 11 13 7663 = true :=
  boundedSieve_of_children class_14_7663 class_14_15855

private theorem class_12_3567 :
    boundedSieve 434 1000 12 12 3567 = true :=
  boundedSieve_of_children class_13_3567 class_13_7663

private theorem class_11_1519 :
    boundedSieve 434 1000 13 11 1519 = true :=
  boundedSieve_of_children class_12_1519 class_12_3567

private theorem class_10_495 :
    boundedSieve 434 1000 14 10 495 = true :=
  boundedSieve_of_children class_11_495 class_11_1519

private theorem singleton_480 : kallFrom (boundedSieve 434 1000 14 10) 480 1 = true :=
  kallFrom_single class_10_480

private theorem singleton_481 : kallFrom (boundedSieve 434 1000 14 10) 481 1 = true :=
  kallFrom_single class_10_481

private theorem range_480_482 : kallFrom (boundedSieve 434 1000 14 10) 480 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_480 singleton_481

private theorem singleton_482 : kallFrom (boundedSieve 434 1000 14 10) 482 1 = true :=
  kallFrom_single class_10_482

private theorem singleton_483 : kallFrom (boundedSieve 434 1000 14 10) 483 1 = true :=
  kallFrom_single class_10_483

private theorem range_482_484 : kallFrom (boundedSieve 434 1000 14 10) 482 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_482 singleton_483

private theorem range_480_484 : kallFrom (boundedSieve 434 1000 14 10) 480 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_480_482 range_482_484

private theorem singleton_484 : kallFrom (boundedSieve 434 1000 14 10) 484 1 = true :=
  kallFrom_single class_10_484

private theorem singleton_485 : kallFrom (boundedSieve 434 1000 14 10) 485 1 = true :=
  kallFrom_single class_10_485

private theorem range_484_486 : kallFrom (boundedSieve 434 1000 14 10) 484 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_484 singleton_485

private theorem singleton_486 : kallFrom (boundedSieve 434 1000 14 10) 486 1 = true :=
  kallFrom_single class_10_486

private theorem singleton_487 : kallFrom (boundedSieve 434 1000 14 10) 487 1 = true :=
  kallFrom_single class_10_487

private theorem range_486_488 : kallFrom (boundedSieve 434 1000 14 10) 486 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_486 singleton_487

private theorem range_484_488 : kallFrom (boundedSieve 434 1000 14 10) 484 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_484_486 range_486_488

private theorem range_480_488 : kallFrom (boundedSieve 434 1000 14 10) 480 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_480_484 range_484_488

private theorem singleton_488 : kallFrom (boundedSieve 434 1000 14 10) 488 1 = true :=
  kallFrom_single class_10_488

private theorem singleton_489 : kallFrom (boundedSieve 434 1000 14 10) 489 1 = true :=
  kallFrom_single class_10_489

private theorem range_488_490 : kallFrom (boundedSieve 434 1000 14 10) 488 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_488 singleton_489

private theorem singleton_490 : kallFrom (boundedSieve 434 1000 14 10) 490 1 = true :=
  kallFrom_single class_10_490

private theorem singleton_491 : kallFrom (boundedSieve 434 1000 14 10) 491 1 = true :=
  kallFrom_single class_10_491

private theorem range_490_492 : kallFrom (boundedSieve 434 1000 14 10) 490 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_490 singleton_491

private theorem range_488_492 : kallFrom (boundedSieve 434 1000 14 10) 488 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_488_490 range_490_492

private theorem singleton_492 : kallFrom (boundedSieve 434 1000 14 10) 492 1 = true :=
  kallFrom_single class_10_492

private theorem singleton_493 : kallFrom (boundedSieve 434 1000 14 10) 493 1 = true :=
  kallFrom_single class_10_493

private theorem range_492_494 : kallFrom (boundedSieve 434 1000 14 10) 492 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_492 singleton_493

private theorem singleton_494 : kallFrom (boundedSieve 434 1000 14 10) 494 1 = true :=
  kallFrom_single class_10_494

private theorem singleton_495 : kallFrom (boundedSieve 434 1000 14 10) 495 1 = true :=
  kallFrom_single class_10_495

private theorem range_494_496 : kallFrom (boundedSieve 434 1000 14 10) 494 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_494 singleton_495

private theorem range_492_496 : kallFrom (boundedSieve 434 1000 14 10) 492 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_492_494 range_494_496

private theorem range_488_496 : kallFrom (boundedSieve 434 1000 14 10) 488 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_488_492 range_492_496

private theorem range_480_496 : kallFrom (boundedSieve 434 1000 14 10) 480 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_480_488 range_488_496

theorem block_480_496 : kallFrom (boundedSieve 434 1000 14 10) 480 16 = true := range_480_496

end Collatz.Certificate
