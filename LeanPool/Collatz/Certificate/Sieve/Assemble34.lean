/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1337
public import LeanPool.Collatz.Certificate.Sieve.Replay1338
public import LeanPool.Collatz.Certificate.Sieve.Replay1339
public import LeanPool.Collatz.Certificate.Sieve.Replay1340
public import LeanPool.Collatz.Certificate.Sieve.Replay1341
public import LeanPool.Collatz.Certificate.Sieve.Replay1342
public import LeanPool.Collatz.Certificate.Sieve.Replay1343
public import LeanPool.Collatz.Certificate.Sieve.Replay1344
public import LeanPool.Collatz.Certificate.Sieve.Replay1345
public import LeanPool.Collatz.Certificate.Sieve.Replay1346
public import LeanPool.Collatz.Certificate.Sieve.Replay1347
public import LeanPool.Collatz.Certificate.Sieve.Replay1348
public import LeanPool.Collatz.Certificate.Sieve.Replay1349
public import LeanPool.Collatz.Certificate.Sieve.Replay1350
public import LeanPool.Collatz.Certificate.Sieve.Replay1351
public import LeanPool.Collatz.Certificate.Sieve.Replay1352
public import LeanPool.Collatz.Certificate.Sieve.Replay1353
public import LeanPool.Collatz.Certificate.Sieve.Replay1354
public import LeanPool.Collatz.Certificate.Sieve.Replay1355
public import LeanPool.Collatz.Certificate.Sieve.Replay1356
public import LeanPool.Collatz.Certificate.Sieve.Replay1357
public import LeanPool.Collatz.Certificate.Sieve.Replay1358
public import LeanPool.Collatz.Certificate.Sieve.Replay1359
public import LeanPool.Collatz.Certificate.Sieve.Replay1360
public import LeanPool.Collatz.Certificate.Sieve.Replay1361
public import LeanPool.Collatz.Certificate.Sieve.Replay1362
public import LeanPool.Collatz.Certificate.Sieve.Replay1363
public import LeanPool.Collatz.Certificate.Sieve.Replay1364
public import LeanPool.Collatz.Certificate.Sieve.Replay1365
public import LeanPool.Collatz.Certificate.Sieve.Replay1366
public import LeanPool.Collatz.Certificate.Sieve.Replay1367
public import LeanPool.Collatz.Certificate.Sieve.Replay1368
public import LeanPool.Collatz.Certificate.Sieve.Replay1369
public import LeanPool.Collatz.Certificate.Sieve.Replay1370
public import LeanPool.Collatz.Certificate.Sieve.Replay1371
public import LeanPool.Collatz.Certificate.Sieve.Replay1372
public import LeanPool.Collatz.Certificate.Sieve.Replay1373
public import LeanPool.Collatz.Certificate.Sieve.Replay1374
public import LeanPool.Collatz.Certificate.Sieve.Replay1375
public import LeanPool.Collatz.Certificate.Sieve.Replay1376
public import LeanPool.Collatz.Certificate.Sieve.Replay1377
public import LeanPool.Collatz.Certificate.Sieve.Replay1378
public import LeanPool.Collatz.Certificate.Sieve.Replay1379
public import LeanPool.Collatz.Certificate.Sieve.Replay1380
public import LeanPool.Collatz.Certificate.Sieve.Replay1381
public import LeanPool.Collatz.Certificate.Sieve.Replay1382
public import LeanPool.Collatz.Certificate.Sieve.Replay1383
public import LeanPool.Collatz.Certificate.Sieve.Replay1384

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_49711 :
    boundedSieve 434 1000 8 16 49711 = true :=
  boundedSieve_of_children class_17_49711 class_17_115247

private theorem class_15_16943 :
    boundedSieve 434 1000 9 15 16943 = true :=
  boundedSieve_of_children class_16_16943 class_16_49711

private theorem class_14_559 :
    boundedSieve 434 1000 10 14 559 = true :=
  boundedSieve_of_children class_15_559 class_15_16943

private theorem class_16_8751 :
    boundedSieve 434 1000 8 16 8751 = true :=
  boundedSieve_of_children class_17_8751 class_17_74287

private theorem class_15_8751 :
    boundedSieve 434 1000 9 15 8751 = true :=
  boundedSieve_of_children class_16_8751 class_16_41519

private theorem class_16_25135 :
    boundedSieve 434 1000 8 16 25135 = true :=
  boundedSieve_of_children class_17_25135 class_17_90671

private theorem class_16_57903 :
    boundedSieve 434 1000 8 16 57903 = true :=
  boundedSieve_of_children class_17_57903 class_17_123439

private theorem class_15_25135 :
    boundedSieve 434 1000 9 15 25135 = true :=
  boundedSieve_of_children class_16_25135 class_16_57903

private theorem class_14_8751 :
    boundedSieve 434 1000 10 14 8751 = true :=
  boundedSieve_of_children class_15_8751 class_15_25135

private theorem class_13_559 :
    boundedSieve 434 1000 11 13 559 = true :=
  boundedSieve_of_children class_14_559 class_14_8751

private theorem class_16_12847 :
    boundedSieve 434 1000 8 16 12847 = true :=
  boundedSieve_of_children class_17_12847 class_17_78383

private theorem class_15_12847 :
    boundedSieve 434 1000 9 15 12847 = true :=
  boundedSieve_of_children class_16_12847 class_16_45615

private theorem class_14_12847 :
    boundedSieve 434 1000 10 14 12847 = true :=
  boundedSieve_of_children class_15_12847 class_15_29231

private theorem class_13_4655 :
    boundedSieve 434 1000 11 13 4655 = true :=
  boundedSieve_of_children class_14_4655 class_14_12847

private theorem class_12_559 :
    boundedSieve 434 1000 12 12 559 = true :=
  boundedSieve_of_children class_13_559 class_13_4655

private theorem class_16_55855 :
    boundedSieve 434 1000 8 16 55855 = true :=
  boundedSieve_of_children class_17_55855 class_17_121391

private theorem class_15_23087 :
    boundedSieve 434 1000 9 15 23087 = true :=
  boundedSieve_of_children class_16_23087 class_16_55855

private theorem class_14_6703 :
    boundedSieve 434 1000 10 14 6703 = true :=
  boundedSieve_of_children class_15_6703 class_15_23087

private theorem class_13_6703 :
    boundedSieve 434 1000 11 13 6703 = true :=
  boundedSieve_of_children class_14_6703 class_14_14895

private theorem class_12_2607 :
    boundedSieve 434 1000 12 12 2607 = true :=
  boundedSieve_of_children class_13_2607 class_13_6703

private theorem class_11_559 :
    boundedSieve 434 1000 13 11 559 = true :=
  boundedSieve_of_children class_12_559 class_12_2607

private theorem class_16_1583 :
    boundedSieve 434 1000 8 16 1583 = true :=
  boundedSieve_of_children class_17_1583 class_17_67119

private theorem class_16_34351 :
    boundedSieve 434 1000 8 16 34351 = true :=
  boundedSieve_of_children class_17_34351 class_17_99887

private theorem class_15_1583 :
    boundedSieve 434 1000 9 15 1583 = true :=
  boundedSieve_of_children class_16_1583 class_16_34351

private theorem class_16_17967 :
    boundedSieve 434 1000 8 16 17967 = true :=
  boundedSieve_of_children class_17_17967 class_17_83503

private theorem class_15_17967 :
    boundedSieve 434 1000 9 15 17967 = true :=
  boundedSieve_of_children class_16_17967 class_16_50735

private theorem class_14_1583 :
    boundedSieve 434 1000 10 14 1583 = true :=
  boundedSieve_of_children class_15_1583 class_15_17967

private theorem class_16_9775 :
    boundedSieve 434 1000 8 16 9775 = true :=
  boundedSieve_of_children class_17_9775 class_17_75311

private theorem class_16_42543 :
    boundedSieve 434 1000 8 16 42543 = true :=
  boundedSieve_of_children class_17_42543 class_17_108079

private theorem class_15_9775 :
    boundedSieve 434 1000 9 15 9775 = true :=
  boundedSieve_of_children class_16_9775 class_16_42543

private theorem class_16_26159 :
    boundedSieve 434 1000 8 16 26159 = true :=
  boundedSieve_of_children class_17_26159 class_17_91695

private theorem class_16_58927 :
    boundedSieve 434 1000 8 16 58927 = true :=
  boundedSieve_of_children class_17_58927 class_17_124463

private theorem class_15_26159 :
    boundedSieve 434 1000 9 15 26159 = true :=
  boundedSieve_of_children class_16_26159 class_16_58927

private theorem class_14_9775 :
    boundedSieve 434 1000 10 14 9775 = true :=
  boundedSieve_of_children class_15_9775 class_15_26159

private theorem class_13_1583 :
    boundedSieve 434 1000 11 13 1583 = true :=
  boundedSieve_of_children class_14_1583 class_14_9775

private theorem class_16_5679 :
    boundedSieve 434 1000 8 16 5679 = true :=
  boundedSieve_of_children class_17_5679 class_17_71215

private theorem class_15_5679 :
    boundedSieve 434 1000 9 15 5679 = true :=
  boundedSieve_of_children class_16_5679 class_16_38447

private theorem class_16_22063 :
    boundedSieve 434 1000 8 16 22063 = true :=
  boundedSieve_of_children class_17_22063 class_17_87599

private theorem class_16_54831 :
    boundedSieve 434 1000 8 16 54831 = true :=
  boundedSieve_of_children class_17_54831 class_17_120367

private theorem class_15_22063 :
    boundedSieve 434 1000 9 15 22063 = true :=
  boundedSieve_of_children class_16_22063 class_16_54831

private theorem class_14_5679 :
    boundedSieve 434 1000 10 14 5679 = true :=
  boundedSieve_of_children class_15_5679 class_15_22063

private theorem class_16_46639 :
    boundedSieve 434 1000 8 16 46639 = true :=
  boundedSieve_of_children class_17_46639 class_17_112175

private theorem class_15_13871 :
    boundedSieve 434 1000 9 15 13871 = true :=
  boundedSieve_of_children class_16_13871 class_16_46639

private theorem class_14_13871 :
    boundedSieve 434 1000 10 14 13871 = true :=
  boundedSieve_of_children class_15_13871 class_15_30255

private theorem class_13_5679 :
    boundedSieve 434 1000 11 13 5679 = true :=
  boundedSieve_of_children class_14_5679 class_14_13871

private theorem class_12_1583 :
    boundedSieve 434 1000 12 12 1583 = true :=
  boundedSieve_of_children class_13_1583 class_13_5679

private theorem class_16_3631 :
    boundedSieve 434 1000 8 16 3631 = true :=
  boundedSieve_of_children class_17_3631 class_17_69167

private theorem class_16_36399 :
    boundedSieve 434 1000 8 16 36399 = true :=
  boundedSieve_of_children class_17_36399 class_17_101935

private theorem class_15_3631 :
    boundedSieve 434 1000 9 15 3631 = true :=
  boundedSieve_of_children class_16_3631 class_16_36399

private theorem class_16_20015 :
    boundedSieve 434 1000 8 16 20015 = true :=
  boundedSieve_of_children class_17_20015 class_17_85551

private theorem class_15_20015 :
    boundedSieve 434 1000 9 15 20015 = true :=
  boundedSieve_of_children class_16_20015 class_16_52783

private theorem class_14_3631 :
    boundedSieve 434 1000 10 14 3631 = true :=
  boundedSieve_of_children class_15_3631 class_15_20015

private theorem class_16_60975 :
    boundedSieve 434 1000 8 16 60975 = true :=
  boundedSieve_of_children class_17_60975 class_17_126511

private theorem class_15_28207 :
    boundedSieve 434 1000 9 15 28207 = true :=
  boundedSieve_of_children class_16_28207 class_16_60975

private theorem class_14_11823 :
    boundedSieve 434 1000 10 14 11823 = true :=
  boundedSieve_of_children class_15_11823 class_15_28207

private theorem class_13_3631 :
    boundedSieve 434 1000 11 13 3631 = true :=
  boundedSieve_of_children class_14_3631 class_14_11823

private theorem class_16_24111 :
    boundedSieve 434 1000 8 16 24111 = true :=
  boundedSieve_of_children class_17_24111 class_17_89647

private theorem class_15_24111 :
    boundedSieve 434 1000 9 15 24111 = true :=
  boundedSieve_of_children class_16_24111 class_16_56879

private theorem class_14_7727 :
    boundedSieve 434 1000 10 14 7727 = true :=
  boundedSieve_of_children class_15_7727 class_15_24111

private theorem class_13_7727 :
    boundedSieve 434 1000 11 13 7727 = true :=
  boundedSieve_of_children class_14_7727 class_14_15919

private theorem class_12_3631 :
    boundedSieve 434 1000 12 12 3631 = true :=
  boundedSieve_of_children class_13_3631 class_13_7727

private theorem class_11_1583 :
    boundedSieve 434 1000 13 11 1583 = true :=
  boundedSieve_of_children class_12_1583 class_12_3631

private theorem class_10_559 :
    boundedSieve 434 1000 14 10 559 = true :=
  boundedSieve_of_children class_11_559 class_11_1583

private theorem singleton_544 : kallFrom (boundedSieve 434 1000 14 10) 544 1 = true :=
  kallFrom_single class_10_544

private theorem singleton_545 : kallFrom (boundedSieve 434 1000 14 10) 545 1 = true :=
  kallFrom_single class_10_545

private theorem range_544_546 : kallFrom (boundedSieve 434 1000 14 10) 544 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_544 singleton_545

private theorem singleton_546 : kallFrom (boundedSieve 434 1000 14 10) 546 1 = true :=
  kallFrom_single class_10_546

private theorem singleton_547 : kallFrom (boundedSieve 434 1000 14 10) 547 1 = true :=
  kallFrom_single class_10_547

private theorem range_546_548 : kallFrom (boundedSieve 434 1000 14 10) 546 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_546 singleton_547

private theorem range_544_548 : kallFrom (boundedSieve 434 1000 14 10) 544 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_544_546 range_546_548

private theorem singleton_548 : kallFrom (boundedSieve 434 1000 14 10) 548 1 = true :=
  kallFrom_single class_10_548

private theorem singleton_549 : kallFrom (boundedSieve 434 1000 14 10) 549 1 = true :=
  kallFrom_single class_10_549

private theorem range_548_550 : kallFrom (boundedSieve 434 1000 14 10) 548 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_548 singleton_549

private theorem singleton_550 : kallFrom (boundedSieve 434 1000 14 10) 550 1 = true :=
  kallFrom_single class_10_550

private theorem singleton_551 : kallFrom (boundedSieve 434 1000 14 10) 551 1 = true :=
  kallFrom_single class_10_551

private theorem range_550_552 : kallFrom (boundedSieve 434 1000 14 10) 550 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_550 singleton_551

private theorem range_548_552 : kallFrom (boundedSieve 434 1000 14 10) 548 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_548_550 range_550_552

private theorem range_544_552 : kallFrom (boundedSieve 434 1000 14 10) 544 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_544_548 range_548_552

private theorem singleton_552 : kallFrom (boundedSieve 434 1000 14 10) 552 1 = true :=
  kallFrom_single class_10_552

private theorem singleton_553 : kallFrom (boundedSieve 434 1000 14 10) 553 1 = true :=
  kallFrom_single class_10_553

private theorem range_552_554 : kallFrom (boundedSieve 434 1000 14 10) 552 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_552 singleton_553

private theorem singleton_554 : kallFrom (boundedSieve 434 1000 14 10) 554 1 = true :=
  kallFrom_single class_10_554

private theorem singleton_555 : kallFrom (boundedSieve 434 1000 14 10) 555 1 = true :=
  kallFrom_single class_10_555

private theorem range_554_556 : kallFrom (boundedSieve 434 1000 14 10) 554 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_554 singleton_555

private theorem range_552_556 : kallFrom (boundedSieve 434 1000 14 10) 552 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_552_554 range_554_556

private theorem singleton_556 : kallFrom (boundedSieve 434 1000 14 10) 556 1 = true :=
  kallFrom_single class_10_556

private theorem singleton_557 : kallFrom (boundedSieve 434 1000 14 10) 557 1 = true :=
  kallFrom_single class_10_557

private theorem range_556_558 : kallFrom (boundedSieve 434 1000 14 10) 556 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_556 singleton_557

private theorem singleton_558 : kallFrom (boundedSieve 434 1000 14 10) 558 1 = true :=
  kallFrom_single class_10_558

private theorem singleton_559 : kallFrom (boundedSieve 434 1000 14 10) 559 1 = true :=
  kallFrom_single class_10_559

private theorem range_558_560 : kallFrom (boundedSieve 434 1000 14 10) 558 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_558 singleton_559

private theorem range_556_560 : kallFrom (boundedSieve 434 1000 14 10) 556 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_556_558 range_558_560

private theorem range_552_560 : kallFrom (boundedSieve 434 1000 14 10) 552 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_552_556 range_556_560

private theorem range_544_560 : kallFrom (boundedSieve 434 1000 14 10) 544 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_544_552 range_552_560

theorem block_544_560 : kallFrom (boundedSieve 434 1000 14 10) 544 16 = true := range_544_560

end Collatz.Certificate
