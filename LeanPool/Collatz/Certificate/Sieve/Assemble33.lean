/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1301
public import LeanPool.Collatz.Certificate.Sieve.Replay1302
public import LeanPool.Collatz.Certificate.Sieve.Replay1303
public import LeanPool.Collatz.Certificate.Sieve.Replay1304
public import LeanPool.Collatz.Certificate.Sieve.Replay1305
public import LeanPool.Collatz.Certificate.Sieve.Replay1306
public import LeanPool.Collatz.Certificate.Sieve.Replay1307
public import LeanPool.Collatz.Certificate.Sieve.Replay1308
public import LeanPool.Collatz.Certificate.Sieve.Replay1309
public import LeanPool.Collatz.Certificate.Sieve.Replay1310
public import LeanPool.Collatz.Certificate.Sieve.Replay1311
public import LeanPool.Collatz.Certificate.Sieve.Replay1312
public import LeanPool.Collatz.Certificate.Sieve.Replay1313
public import LeanPool.Collatz.Certificate.Sieve.Replay1314
public import LeanPool.Collatz.Certificate.Sieve.Replay1315
public import LeanPool.Collatz.Certificate.Sieve.Replay1316
public import LeanPool.Collatz.Certificate.Sieve.Replay1317
public import LeanPool.Collatz.Certificate.Sieve.Replay1318
public import LeanPool.Collatz.Certificate.Sieve.Replay1319
public import LeanPool.Collatz.Certificate.Sieve.Replay1320
public import LeanPool.Collatz.Certificate.Sieve.Replay1321
public import LeanPool.Collatz.Certificate.Sieve.Replay1322
public import LeanPool.Collatz.Certificate.Sieve.Replay1323
public import LeanPool.Collatz.Certificate.Sieve.Replay1324
public import LeanPool.Collatz.Certificate.Sieve.Replay1325
public import LeanPool.Collatz.Certificate.Sieve.Replay1326
public import LeanPool.Collatz.Certificate.Sieve.Replay1327
public import LeanPool.Collatz.Certificate.Sieve.Replay1328
public import LeanPool.Collatz.Certificate.Sieve.Replay1329
public import LeanPool.Collatz.Certificate.Sieve.Replay1330
public import LeanPool.Collatz.Certificate.Sieve.Replay1331
public import LeanPool.Collatz.Certificate.Sieve.Replay1332
public import LeanPool.Collatz.Certificate.Sieve.Replay1333
public import LeanPool.Collatz.Certificate.Sieve.Replay1334
public import LeanPool.Collatz.Certificate.Sieve.Replay1335
public import LeanPool.Collatz.Certificate.Sieve.Replay1336
public import LeanPool.Collatz.Certificate.Sieve.Replay1337

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_53787 :
    boundedSieve 434 1000 8 16 53787 = true :=
  boundedSieve_of_children class_17_53787 class_17_119323

private theorem class_15_21019 :
    boundedSieve 434 1000 9 15 21019 = true :=
  boundedSieve_of_children class_16_21019 class_16_53787

private theorem class_14_4635 :
    boundedSieve 434 1000 10 14 4635 = true :=
  boundedSieve_of_children class_15_4635 class_15_21019

private theorem class_13_4635 :
    boundedSieve 434 1000 11 13 4635 = true :=
  boundedSieve_of_children class_14_4635 class_14_12827

private theorem class_12_539 :
    boundedSieve 434 1000 12 12 539 = true :=
  boundedSieve_of_children class_13_539 class_13_4635

private theorem class_11_539 :
    boundedSieve 434 1000 13 11 539 = true :=
  boundedSieve_of_children class_12_539 class_12_2587

private theorem class_16_22043 :
    boundedSieve 434 1000 8 16 22043 = true :=
  boundedSieve_of_children class_17_22043 class_17_87579

private theorem class_15_22043 :
    boundedSieve 434 1000 9 15 22043 = true :=
  boundedSieve_of_children class_16_22043 class_16_54811

private theorem class_14_5659 :
    boundedSieve 434 1000 10 14 5659 = true :=
  boundedSieve_of_children class_15_5659 class_15_22043

private theorem class_13_5659 :
    boundedSieve 434 1000 11 13 5659 = true :=
  boundedSieve_of_children class_14_5659 class_14_13851

private theorem class_12_1563 :
    boundedSieve 434 1000 12 12 1563 = true :=
  boundedSieve_of_children class_13_1563 class_13_5659

private theorem class_16_44571 :
    boundedSieve 434 1000 8 16 44571 = true :=
  boundedSieve_of_children class_17_44571 class_17_110107

private theorem class_15_11803 :
    boundedSieve 434 1000 9 15 11803 = true :=
  boundedSieve_of_children class_16_11803 class_16_44571

private theorem class_14_11803 :
    boundedSieve 434 1000 10 14 11803 = true :=
  boundedSieve_of_children class_15_11803 class_15_28187

private theorem class_13_3611 :
    boundedSieve 434 1000 11 13 3611 = true :=
  boundedSieve_of_children class_14_3611 class_14_11803

private theorem class_16_40475 :
    boundedSieve 434 1000 8 16 40475 = true :=
  boundedSieve_of_children class_17_40475 class_17_106011

private theorem class_15_7707 :
    boundedSieve 434 1000 9 15 7707 = true :=
  boundedSieve_of_children class_16_7707 class_16_40475

private theorem class_16_24091 :
    boundedSieve 434 1000 8 16 24091 = true :=
  boundedSieve_of_children class_17_24091 class_17_89627

private theorem class_16_56859 :
    boundedSieve 434 1000 8 16 56859 = true :=
  boundedSieve_of_children class_17_56859 class_17_122395

private theorem class_15_24091 :
    boundedSieve 434 1000 9 15 24091 = true :=
  boundedSieve_of_children class_16_24091 class_16_56859

private theorem class_14_7707 :
    boundedSieve 434 1000 10 14 7707 = true :=
  boundedSieve_of_children class_15_7707 class_15_24091

private theorem class_16_15899 :
    boundedSieve 434 1000 8 16 15899 = true :=
  boundedSieve_of_children class_17_15899 class_17_81435

private theorem class_15_15899 :
    boundedSieve 434 1000 9 15 15899 = true :=
  boundedSieve_of_children class_16_15899 class_16_48667

private theorem class_14_15899 :
    boundedSieve 434 1000 10 14 15899 = true :=
  boundedSieve_of_children class_15_15899 class_15_32283

private theorem class_13_7707 :
    boundedSieve 434 1000 11 13 7707 = true :=
  boundedSieve_of_children class_14_7707 class_14_15899

private theorem class_12_3611 :
    boundedSieve 434 1000 12 12 3611 = true :=
  boundedSieve_of_children class_13_3611 class_13_7707

private theorem class_11_1563 :
    boundedSieve 434 1000 13 11 1563 = true :=
  boundedSieve_of_children class_12_1563 class_12_3611

private theorem class_10_539 :
    boundedSieve 434 1000 14 10 539 = true :=
  boundedSieve_of_children class_11_539 class_11_1563

private theorem class_16_29215 :
    boundedSieve 434 1000 8 16 29215 = true :=
  boundedSieve_of_children class_17_29215 class_17_94751

private theorem class_15_29215 :
    boundedSieve 434 1000 9 15 29215 = true :=
  boundedSieve_of_children class_16_29215 class_16_61983

private theorem class_14_12831 :
    boundedSieve 434 1000 10 14 12831 = true :=
  boundedSieve_of_children class_15_12831 class_15_29215

private theorem class_13_4639 :
    boundedSieve 434 1000 11 13 4639 = true :=
  boundedSieve_of_children class_14_4639 class_14_12831

private theorem class_12_543 :
    boundedSieve 434 1000 12 12 543 = true :=
  boundedSieve_of_children class_13_543 class_13_4639

private theorem class_11_543 :
    boundedSieve 434 1000 13 11 543 = true :=
  boundedSieve_of_children class_12_543 class_12_2591

private theorem class_16_63007 :
    boundedSieve 434 1000 8 16 63007 = true :=
  boundedSieve_of_children class_17_63007 class_17_128543

private theorem class_15_30239 :
    boundedSieve 434 1000 9 15 30239 = true :=
  boundedSieve_of_children class_16_30239 class_16_63007

private theorem class_14_13855 :
    boundedSieve 434 1000 10 14 13855 = true :=
  boundedSieve_of_children class_15_13855 class_15_30239

private theorem class_13_5663 :
    boundedSieve 434 1000 11 13 5663 = true :=
  boundedSieve_of_children class_14_5663 class_14_13855

private theorem class_12_1567 :
    boundedSieve 434 1000 12 12 1567 = true :=
  boundedSieve_of_children class_13_1567 class_13_5663

private theorem class_16_19999 :
    boundedSieve 434 1000 8 16 19999 = true :=
  boundedSieve_of_children class_17_19999 class_17_85535

private theorem class_15_19999 :
    boundedSieve 434 1000 9 15 19999 = true :=
  boundedSieve_of_children class_16_19999 class_16_52767

private theorem class_14_3615 :
    boundedSieve 434 1000 10 14 3615 = true :=
  boundedSieve_of_children class_15_3615 class_15_19999

private theorem class_13_3615 :
    boundedSieve 434 1000 11 13 3615 = true :=
  boundedSieve_of_children class_14_3615 class_14_11807

private theorem class_16_56863 :
    boundedSieve 434 1000 8 16 56863 = true :=
  boundedSieve_of_children class_17_56863 class_17_122399

private theorem class_15_24095 :
    boundedSieve 434 1000 9 15 24095 = true :=
  boundedSieve_of_children class_16_24095 class_16_56863

private theorem class_14_7711 :
    boundedSieve 434 1000 10 14 7711 = true :=
  boundedSieve_of_children class_15_7711 class_15_24095

private theorem class_16_15903 :
    boundedSieve 434 1000 8 16 15903 = true :=
  boundedSieve_of_children class_17_15903 class_17_81439

private theorem class_15_15903 :
    boundedSieve 434 1000 9 15 15903 = true :=
  boundedSieve_of_children class_16_15903 class_16_48671

private theorem class_16_32287 :
    boundedSieve 434 1000 8 16 32287 = true :=
  boundedSieve_of_children class_17_32287 class_17_97823

private theorem class_16_65055 :
    boundedSieve 434 1000 8 16 65055 = true :=
  boundedSieve_of_children class_17_65055 class_17_130591

private theorem class_15_32287 :
    boundedSieve 434 1000 9 15 32287 = true :=
  boundedSieve_of_children class_16_32287 class_16_65055

private theorem class_14_15903 :
    boundedSieve 434 1000 10 14 15903 = true :=
  boundedSieve_of_children class_15_15903 class_15_32287

private theorem class_13_7711 :
    boundedSieve 434 1000 11 13 7711 = true :=
  boundedSieve_of_children class_14_7711 class_14_15903

private theorem class_12_3615 :
    boundedSieve 434 1000 12 12 3615 = true :=
  boundedSieve_of_children class_13_3615 class_13_7711

private theorem class_11_1567 :
    boundedSieve 434 1000 13 11 1567 = true :=
  boundedSieve_of_children class_12_1567 class_12_3615

private theorem class_10_543 :
    boundedSieve 434 1000 14 10 543 = true :=
  boundedSieve_of_children class_11_543 class_11_1567

private theorem singleton_528 : kallFrom (boundedSieve 434 1000 14 10) 528 1 = true :=
  kallFrom_single class_10_528

private theorem singleton_529 : kallFrom (boundedSieve 434 1000 14 10) 529 1 = true :=
  kallFrom_single class_10_529

private theorem range_528_530 : kallFrom (boundedSieve 434 1000 14 10) 528 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_528 singleton_529

private theorem singleton_530 : kallFrom (boundedSieve 434 1000 14 10) 530 1 = true :=
  kallFrom_single class_10_530

private theorem singleton_531 : kallFrom (boundedSieve 434 1000 14 10) 531 1 = true :=
  kallFrom_single class_10_531

private theorem range_530_532 : kallFrom (boundedSieve 434 1000 14 10) 530 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_530 singleton_531

private theorem range_528_532 : kallFrom (boundedSieve 434 1000 14 10) 528 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_528_530 range_530_532

private theorem singleton_532 : kallFrom (boundedSieve 434 1000 14 10) 532 1 = true :=
  kallFrom_single class_10_532

private theorem singleton_533 : kallFrom (boundedSieve 434 1000 14 10) 533 1 = true :=
  kallFrom_single class_10_533

private theorem range_532_534 : kallFrom (boundedSieve 434 1000 14 10) 532 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_532 singleton_533

private theorem singleton_534 : kallFrom (boundedSieve 434 1000 14 10) 534 1 = true :=
  kallFrom_single class_10_534

private theorem singleton_535 : kallFrom (boundedSieve 434 1000 14 10) 535 1 = true :=
  kallFrom_single class_10_535

private theorem range_534_536 : kallFrom (boundedSieve 434 1000 14 10) 534 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_534 singleton_535

private theorem range_532_536 : kallFrom (boundedSieve 434 1000 14 10) 532 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_532_534 range_534_536

private theorem range_528_536 : kallFrom (boundedSieve 434 1000 14 10) 528 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_528_532 range_532_536

private theorem singleton_536 : kallFrom (boundedSieve 434 1000 14 10) 536 1 = true :=
  kallFrom_single class_10_536

private theorem singleton_537 : kallFrom (boundedSieve 434 1000 14 10) 537 1 = true :=
  kallFrom_single class_10_537

private theorem range_536_538 : kallFrom (boundedSieve 434 1000 14 10) 536 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_536 singleton_537

private theorem singleton_538 : kallFrom (boundedSieve 434 1000 14 10) 538 1 = true :=
  kallFrom_single class_10_538

private theorem singleton_539 : kallFrom (boundedSieve 434 1000 14 10) 539 1 = true :=
  kallFrom_single class_10_539

private theorem range_538_540 : kallFrom (boundedSieve 434 1000 14 10) 538 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_538 singleton_539

private theorem range_536_540 : kallFrom (boundedSieve 434 1000 14 10) 536 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_536_538 range_538_540

private theorem singleton_540 : kallFrom (boundedSieve 434 1000 14 10) 540 1 = true :=
  kallFrom_single class_10_540

private theorem singleton_541 : kallFrom (boundedSieve 434 1000 14 10) 541 1 = true :=
  kallFrom_single class_10_541

private theorem range_540_542 : kallFrom (boundedSieve 434 1000 14 10) 540 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_540 singleton_541

private theorem singleton_542 : kallFrom (boundedSieve 434 1000 14 10) 542 1 = true :=
  kallFrom_single class_10_542

private theorem singleton_543 : kallFrom (boundedSieve 434 1000 14 10) 543 1 = true :=
  kallFrom_single class_10_543

private theorem range_542_544 : kallFrom (boundedSieve 434 1000 14 10) 542 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_542 singleton_543

private theorem range_540_544 : kallFrom (boundedSieve 434 1000 14 10) 540 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_540_542 range_542_544

private theorem range_536_544 : kallFrom (boundedSieve 434 1000 14 10) 536 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_536_540 range_540_544

private theorem range_528_544 : kallFrom (boundedSieve 434 1000 14 10) 528 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_528_536 range_536_544

theorem block_528_544 : kallFrom (boundedSieve 434 1000 14 10) 528 16 = true := range_528_544

end Collatz.Certificate
