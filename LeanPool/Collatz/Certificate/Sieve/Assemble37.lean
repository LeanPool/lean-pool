/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1385
public import LeanPool.Collatz.Certificate.Sieve.Replay1386
public import LeanPool.Collatz.Certificate.Sieve.Replay1387
public import LeanPool.Collatz.Certificate.Sieve.Replay1388
public import LeanPool.Collatz.Certificate.Sieve.Replay1389
public import LeanPool.Collatz.Certificate.Sieve.Replay1390
public import LeanPool.Collatz.Certificate.Sieve.Replay1391
public import LeanPool.Collatz.Certificate.Sieve.Replay1392
public import LeanPool.Collatz.Certificate.Sieve.Replay1393
public import LeanPool.Collatz.Certificate.Sieve.Replay1394
public import LeanPool.Collatz.Certificate.Sieve.Replay1395
public import LeanPool.Collatz.Certificate.Sieve.Replay1396
public import LeanPool.Collatz.Certificate.Sieve.Replay1397
public import LeanPool.Collatz.Certificate.Sieve.Replay1398
public import LeanPool.Collatz.Certificate.Sieve.Replay1399
public import LeanPool.Collatz.Certificate.Sieve.Replay1400

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_49755 :
    boundedSieve 434 1000 8 16 49755 = true :=
  boundedSieve_of_children class_17_49755 class_17_115291

private theorem class_15_16987 :
    boundedSieve 434 1000 9 15 16987 = true :=
  boundedSieve_of_children class_16_16987 class_16_49755

private theorem class_14_603 :
    boundedSieve 434 1000 10 14 603 = true :=
  boundedSieve_of_children class_15_603 class_15_16987

private theorem class_13_603 :
    boundedSieve 434 1000 11 13 603 = true :=
  boundedSieve_of_children class_14_603 class_14_8795

private theorem class_16_21083 :
    boundedSieve 434 1000 8 16 21083 = true :=
  boundedSieve_of_children class_17_21083 class_17_86619

private theorem class_15_21083 :
    boundedSieve 434 1000 9 15 21083 = true :=
  boundedSieve_of_children class_16_21083 class_16_53851

private theorem class_14_4699 :
    boundedSieve 434 1000 10 14 4699 = true :=
  boundedSieve_of_children class_15_4699 class_15_21083

private theorem class_16_45659 :
    boundedSieve 434 1000 8 16 45659 = true :=
  boundedSieve_of_children class_17_45659 class_17_111195

private theorem class_15_12891 :
    boundedSieve 434 1000 9 15 12891 = true :=
  boundedSieve_of_children class_16_12891 class_16_45659

private theorem class_16_29275 :
    boundedSieve 434 1000 8 16 29275 = true :=
  boundedSieve_of_children class_17_29275 class_17_94811

private theorem class_16_62043 :
    boundedSieve 434 1000 8 16 62043 = true :=
  boundedSieve_of_children class_17_62043 class_17_127579

private theorem class_15_29275 :
    boundedSieve 434 1000 9 15 29275 = true :=
  boundedSieve_of_children class_16_29275 class_16_62043

private theorem class_14_12891 :
    boundedSieve 434 1000 10 14 12891 = true :=
  boundedSieve_of_children class_15_12891 class_15_29275

private theorem class_13_4699 :
    boundedSieve 434 1000 11 13 4699 = true :=
  boundedSieve_of_children class_14_4699 class_14_12891

private theorem class_12_603 :
    boundedSieve 434 1000 12 12 603 = true :=
  boundedSieve_of_children class_13_603 class_13_4699

private theorem class_16_27227 :
    boundedSieve 434 1000 8 16 27227 = true :=
  boundedSieve_of_children class_17_27227 class_17_92763

private theorem class_15_27227 :
    boundedSieve 434 1000 9 15 27227 = true :=
  boundedSieve_of_children class_16_27227 class_16_59995

private theorem class_14_10843 :
    boundedSieve 434 1000 10 14 10843 = true :=
  boundedSieve_of_children class_15_10843 class_15_27227

private theorem class_13_2651 :
    boundedSieve 434 1000 11 13 2651 = true :=
  boundedSieve_of_children class_14_2651 class_14_10843

private theorem class_12_2651 :
    boundedSieve 434 1000 12 12 2651 = true :=
  boundedSieve_of_children class_13_2651 class_13_6747

private theorem class_11_603 :
    boundedSieve 434 1000 13 11 603 = true :=
  boundedSieve_of_children class_12_603 class_12_2651

private theorem class_16_58971 :
    boundedSieve 434 1000 8 16 58971 = true :=
  boundedSieve_of_children class_17_58971 class_17_124507

private theorem class_15_26203 :
    boundedSieve 434 1000 9 15 26203 = true :=
  boundedSieve_of_children class_16_26203 class_16_58971

private theorem class_14_9819 :
    boundedSieve 434 1000 10 14 9819 = true :=
  boundedSieve_of_children class_15_9819 class_15_26203

private theorem class_13_1627 :
    boundedSieve 434 1000 11 13 1627 = true :=
  boundedSieve_of_children class_14_1627 class_14_9819

private theorem class_12_1627 :
    boundedSieve 434 1000 12 12 1627 = true :=
  boundedSieve_of_children class_13_1627 class_13_5723

private theorem class_11_1627 :
    boundedSieve 434 1000 13 11 1627 = true :=
  boundedSieve_of_children class_12_1627 class_12_3675

private theorem class_10_603 :
    boundedSieve 434 1000 14 10 603 = true :=
  boundedSieve_of_children class_11_603 class_11_1627

private theorem singleton_592 : kallFrom (boundedSieve 434 1000 14 10) 592 1 = true :=
  kallFrom_single class_10_592

private theorem singleton_593 : kallFrom (boundedSieve 434 1000 14 10) 593 1 = true :=
  kallFrom_single class_10_593

private theorem range_592_594 : kallFrom (boundedSieve 434 1000 14 10) 592 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_592 singleton_593

private theorem singleton_594 : kallFrom (boundedSieve 434 1000 14 10) 594 1 = true :=
  kallFrom_single class_10_594

private theorem singleton_595 : kallFrom (boundedSieve 434 1000 14 10) 595 1 = true :=
  kallFrom_single class_10_595

private theorem range_594_596 : kallFrom (boundedSieve 434 1000 14 10) 594 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_594 singleton_595

private theorem range_592_596 : kallFrom (boundedSieve 434 1000 14 10) 592 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_592_594 range_594_596

private theorem singleton_596 : kallFrom (boundedSieve 434 1000 14 10) 596 1 = true :=
  kallFrom_single class_10_596

private theorem singleton_597 : kallFrom (boundedSieve 434 1000 14 10) 597 1 = true :=
  kallFrom_single class_10_597

private theorem range_596_598 : kallFrom (boundedSieve 434 1000 14 10) 596 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_596 singleton_597

private theorem singleton_598 : kallFrom (boundedSieve 434 1000 14 10) 598 1 = true :=
  kallFrom_single class_10_598

private theorem singleton_599 : kallFrom (boundedSieve 434 1000 14 10) 599 1 = true :=
  kallFrom_single class_10_599

private theorem range_598_600 : kallFrom (boundedSieve 434 1000 14 10) 598 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_598 singleton_599

private theorem range_596_600 : kallFrom (boundedSieve 434 1000 14 10) 596 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_596_598 range_598_600

private theorem range_592_600 : kallFrom (boundedSieve 434 1000 14 10) 592 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_592_596 range_596_600

private theorem singleton_600 : kallFrom (boundedSieve 434 1000 14 10) 600 1 = true :=
  kallFrom_single class_10_600

private theorem singleton_601 : kallFrom (boundedSieve 434 1000 14 10) 601 1 = true :=
  kallFrom_single class_10_601

private theorem range_600_602 : kallFrom (boundedSieve 434 1000 14 10) 600 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_600 singleton_601

private theorem singleton_602 : kallFrom (boundedSieve 434 1000 14 10) 602 1 = true :=
  kallFrom_single class_10_602

private theorem singleton_603 : kallFrom (boundedSieve 434 1000 14 10) 603 1 = true :=
  kallFrom_single class_10_603

private theorem range_602_604 : kallFrom (boundedSieve 434 1000 14 10) 602 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_602 singleton_603

private theorem range_600_604 : kallFrom (boundedSieve 434 1000 14 10) 600 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_600_602 range_602_604

private theorem singleton_604 : kallFrom (boundedSieve 434 1000 14 10) 604 1 = true :=
  kallFrom_single class_10_604

private theorem singleton_605 : kallFrom (boundedSieve 434 1000 14 10) 605 1 = true :=
  kallFrom_single class_10_605

private theorem range_604_606 : kallFrom (boundedSieve 434 1000 14 10) 604 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_604 singleton_605

private theorem singleton_606 : kallFrom (boundedSieve 434 1000 14 10) 606 1 = true :=
  kallFrom_single class_10_606

private theorem singleton_607 : kallFrom (boundedSieve 434 1000 14 10) 607 1 = true :=
  kallFrom_single class_10_607

private theorem range_606_608 : kallFrom (boundedSieve 434 1000 14 10) 606 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_606 singleton_607

private theorem range_604_608 : kallFrom (boundedSieve 434 1000 14 10) 604 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_604_606 range_606_608

private theorem range_600_608 : kallFrom (boundedSieve 434 1000 14 10) 600 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_600_604 range_604_608

private theorem range_592_608 : kallFrom (boundedSieve 434 1000 14 10) 592 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_592_600 range_600_608

theorem block_592_608 : kallFrom (boundedSieve 434 1000 14 10) 592 16 = true := range_592_608

end Collatz.Certificate
