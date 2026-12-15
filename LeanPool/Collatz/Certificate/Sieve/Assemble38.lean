/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1400
public import LeanPool.Collatz.Certificate.Sieve.Replay1401
public import LeanPool.Collatz.Certificate.Sieve.Replay1402
public import LeanPool.Collatz.Certificate.Sieve.Replay1403
public import LeanPool.Collatz.Certificate.Sieve.Replay1404
public import LeanPool.Collatz.Certificate.Sieve.Replay1405
public import LeanPool.Collatz.Certificate.Sieve.Replay1406
public import LeanPool.Collatz.Certificate.Sieve.Replay1407
public import LeanPool.Collatz.Certificate.Sieve.Replay1408
public import LeanPool.Collatz.Certificate.Sieve.Replay1409
public import LeanPool.Collatz.Certificate.Sieve.Replay1410
public import LeanPool.Collatz.Certificate.Sieve.Replay1411
public import LeanPool.Collatz.Certificate.Sieve.Replay1412
public import LeanPool.Collatz.Certificate.Sieve.Replay1413
public import LeanPool.Collatz.Certificate.Sieve.Replay1414
public import LeanPool.Collatz.Certificate.Sieve.Replay1415
public import LeanPool.Collatz.Certificate.Sieve.Replay1416
public import LeanPool.Collatz.Certificate.Sieve.Replay1417
public import LeanPool.Collatz.Certificate.Sieve.Replay1418
public import LeanPool.Collatz.Certificate.Sieve.Replay1419
public import LeanPool.Collatz.Certificate.Sieve.Replay1420
public import LeanPool.Collatz.Certificate.Sieve.Replay1421
public import LeanPool.Collatz.Certificate.Sieve.Replay1422
public import LeanPool.Collatz.Certificate.Sieve.Replay1423
public import LeanPool.Collatz.Certificate.Sieve.Replay1424
public import LeanPool.Collatz.Certificate.Sieve.Replay1425
public import LeanPool.Collatz.Certificate.Sieve.Replay1426
public import LeanPool.Collatz.Certificate.Sieve.Replay1427
public import LeanPool.Collatz.Certificate.Sieve.Replay1428
public import LeanPool.Collatz.Certificate.Sieve.Replay1429
public import LeanPool.Collatz.Certificate.Sieve.Replay1430
public import LeanPool.Collatz.Certificate.Sieve.Replay1431
public import LeanPool.Collatz.Certificate.Sieve.Replay1432
public import LeanPool.Collatz.Certificate.Sieve.Replay1433
public import LeanPool.Collatz.Certificate.Sieve.Replay1434

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_14951 :
    boundedSieve 434 1000 8 16 14951 = true :=
  boundedSieve_of_children class_17_14951 class_17_80487

private theorem class_15_14951 :
    boundedSieve 434 1000 9 15 14951 = true :=
  boundedSieve_of_children class_16_14951 class_16_47719

private theorem class_14_14951 :
    boundedSieve 434 1000 10 14 14951 = true :=
  boundedSieve_of_children class_15_14951 class_15_31335

private theorem class_13_6759 :
    boundedSieve 434 1000 11 13 6759 = true :=
  boundedSieve_of_children class_14_6759 class_14_14951

private theorem class_12_2663 :
    boundedSieve 434 1000 12 12 2663 = true :=
  boundedSieve_of_children class_13_2663 class_13_6759

private theorem class_11_615 :
    boundedSieve 434 1000 13 11 615 = true :=
  boundedSieve_of_children class_12_615 class_12_2663

private theorem class_16_1639 :
    boundedSieve 434 1000 8 16 1639 = true :=
  boundedSieve_of_children class_17_1639 class_17_67175

private theorem class_15_1639 :
    boundedSieve 434 1000 9 15 1639 = true :=
  boundedSieve_of_children class_16_1639 class_16_34407

private theorem class_16_18023 :
    boundedSieve 434 1000 8 16 18023 = true :=
  boundedSieve_of_children class_17_18023 class_17_83559

private theorem class_16_50791 :
    boundedSieve 434 1000 8 16 50791 = true :=
  boundedSieve_of_children class_17_50791 class_17_116327

private theorem class_15_18023 :
    boundedSieve 434 1000 9 15 18023 = true :=
  boundedSieve_of_children class_16_18023 class_16_50791

private theorem class_14_1639 :
    boundedSieve 434 1000 10 14 1639 = true :=
  boundedSieve_of_children class_15_1639 class_15_18023

private theorem class_16_42599 :
    boundedSieve 434 1000 8 16 42599 = true :=
  boundedSieve_of_children class_17_42599 class_17_108135

private theorem class_15_9831 :
    boundedSieve 434 1000 9 15 9831 = true :=
  boundedSieve_of_children class_16_9831 class_16_42599

private theorem class_14_9831 :
    boundedSieve 434 1000 10 14 9831 = true :=
  boundedSieve_of_children class_15_9831 class_15_26215

private theorem class_13_1639 :
    boundedSieve 434 1000 11 13 1639 = true :=
  boundedSieve_of_children class_14_1639 class_14_9831

private theorem class_16_5735 :
    boundedSieve 434 1000 8 16 5735 = true :=
  boundedSieve_of_children class_17_5735 class_17_71271

private theorem class_15_5735 :
    boundedSieve 434 1000 9 15 5735 = true :=
  boundedSieve_of_children class_16_5735 class_16_38503

private theorem class_14_5735 :
    boundedSieve 434 1000 10 14 5735 = true :=
  boundedSieve_of_children class_15_5735 class_15_22119

private theorem class_13_5735 :
    boundedSieve 434 1000 11 13 5735 = true :=
  boundedSieve_of_children class_14_5735 class_14_13927

private theorem class_12_1639 :
    boundedSieve 434 1000 12 12 1639 = true :=
  boundedSieve_of_children class_13_1639 class_13_5735

private theorem class_16_48743 :
    boundedSieve 434 1000 8 16 48743 = true :=
  boundedSieve_of_children class_17_48743 class_17_114279

private theorem class_15_15975 :
    boundedSieve 434 1000 9 15 15975 = true :=
  boundedSieve_of_children class_16_15975 class_16_48743

private theorem class_14_15975 :
    boundedSieve 434 1000 10 14 15975 = true :=
  boundedSieve_of_children class_15_15975 class_15_32359

private theorem class_13_7783 :
    boundedSieve 434 1000 11 13 7783 = true :=
  boundedSieve_of_children class_14_7783 class_14_15975

private theorem class_12_3687 :
    boundedSieve 434 1000 12 12 3687 = true :=
  boundedSieve_of_children class_13_3687 class_13_7783

private theorem class_11_1639 :
    boundedSieve 434 1000 13 11 1639 = true :=
  boundedSieve_of_children class_12_1639 class_12_3687

private theorem class_10_615 :
    boundedSieve 434 1000 14 10 615 = true :=
  boundedSieve_of_children class_11_615 class_11_1639

private theorem class_16_29295 :
    boundedSieve 434 1000 8 16 29295 = true :=
  boundedSieve_of_children class_17_29295 class_17_94831

private theorem class_15_29295 :
    boundedSieve 434 1000 9 15 29295 = true :=
  boundedSieve_of_children class_16_29295 class_16_62063

private theorem class_14_12911 :
    boundedSieve 434 1000 10 14 12911 = true :=
  boundedSieve_of_children class_15_12911 class_15_29295

private theorem class_13_4719 :
    boundedSieve 434 1000 11 13 4719 = true :=
  boundedSieve_of_children class_14_4719 class_14_12911

private theorem class_12_623 :
    boundedSieve 434 1000 12 12 623 = true :=
  boundedSieve_of_children class_13_623 class_13_4719

private theorem class_16_51823 :
    boundedSieve 434 1000 8 16 51823 = true :=
  boundedSieve_of_children class_17_51823 class_17_117359

private theorem class_15_19055 :
    boundedSieve 434 1000 9 15 19055 = true :=
  boundedSieve_of_children class_16_19055 class_16_51823

private theorem class_14_2671 :
    boundedSieve 434 1000 10 14 2671 = true :=
  boundedSieve_of_children class_15_2671 class_15_19055

private theorem class_13_2671 :
    boundedSieve 434 1000 11 13 2671 = true :=
  boundedSieve_of_children class_14_2671 class_14_10863

private theorem class_16_23151 :
    boundedSieve 434 1000 8 16 23151 = true :=
  boundedSieve_of_children class_17_23151 class_17_88687

private theorem class_15_23151 :
    boundedSieve 434 1000 9 15 23151 = true :=
  boundedSieve_of_children class_16_23151 class_16_55919

private theorem class_14_6767 :
    boundedSieve 434 1000 10 14 6767 = true :=
  boundedSieve_of_children class_15_6767 class_15_23151

private theorem class_16_47727 :
    boundedSieve 434 1000 8 16 47727 = true :=
  boundedSieve_of_children class_17_47727 class_17_113263

private theorem class_15_14959 :
    boundedSieve 434 1000 9 15 14959 = true :=
  boundedSieve_of_children class_16_14959 class_16_47727

private theorem class_16_31343 :
    boundedSieve 434 1000 8 16 31343 = true :=
  boundedSieve_of_children class_17_31343 class_17_96879

private theorem class_16_64111 :
    boundedSieve 434 1000 8 16 64111 = true :=
  boundedSieve_of_children class_17_64111 class_17_129647

private theorem class_15_31343 :
    boundedSieve 434 1000 9 15 31343 = true :=
  boundedSieve_of_children class_16_31343 class_16_64111

private theorem class_14_14959 :
    boundedSieve 434 1000 10 14 14959 = true :=
  boundedSieve_of_children class_15_14959 class_15_31343

private theorem class_13_6767 :
    boundedSieve 434 1000 11 13 6767 = true :=
  boundedSieve_of_children class_14_6767 class_14_14959

private theorem class_12_2671 :
    boundedSieve 434 1000 12 12 2671 = true :=
  boundedSieve_of_children class_13_2671 class_13_6767

private theorem class_11_623 :
    boundedSieve 434 1000 13 11 623 = true :=
  boundedSieve_of_children class_12_623 class_12_2671

private theorem class_16_61039 :
    boundedSieve 434 1000 8 16 61039 = true :=
  boundedSieve_of_children class_17_61039 class_17_126575

private theorem class_15_28271 :
    boundedSieve 434 1000 9 15 28271 = true :=
  boundedSieve_of_children class_16_28271 class_16_61039

private theorem class_14_11887 :
    boundedSieve 434 1000 10 14 11887 = true :=
  boundedSieve_of_children class_15_11887 class_15_28271

private theorem class_13_3695 :
    boundedSieve 434 1000 11 13 3695 = true :=
  boundedSieve_of_children class_14_3695 class_14_11887

private theorem class_12_3695 :
    boundedSieve 434 1000 12 12 3695 = true :=
  boundedSieve_of_children class_13_3695 class_13_7791

private theorem class_11_1647 :
    boundedSieve 434 1000 13 11 1647 = true :=
  boundedSieve_of_children class_12_1647 class_12_3695

private theorem class_10_623 :
    boundedSieve 434 1000 14 10 623 = true :=
  boundedSieve_of_children class_11_623 class_11_1647

private theorem singleton_608 : kallFrom (boundedSieve 434 1000 14 10) 608 1 = true :=
  kallFrom_single class_10_608

private theorem singleton_609 : kallFrom (boundedSieve 434 1000 14 10) 609 1 = true :=
  kallFrom_single class_10_609

private theorem range_608_610 : kallFrom (boundedSieve 434 1000 14 10) 608 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_608 singleton_609

private theorem singleton_610 : kallFrom (boundedSieve 434 1000 14 10) 610 1 = true :=
  kallFrom_single class_10_610

private theorem singleton_611 : kallFrom (boundedSieve 434 1000 14 10) 611 1 = true :=
  kallFrom_single class_10_611

private theorem range_610_612 : kallFrom (boundedSieve 434 1000 14 10) 610 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_610 singleton_611

private theorem range_608_612 : kallFrom (boundedSieve 434 1000 14 10) 608 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_608_610 range_610_612

private theorem singleton_612 : kallFrom (boundedSieve 434 1000 14 10) 612 1 = true :=
  kallFrom_single class_10_612

private theorem singleton_613 : kallFrom (boundedSieve 434 1000 14 10) 613 1 = true :=
  kallFrom_single class_10_613

private theorem range_612_614 : kallFrom (boundedSieve 434 1000 14 10) 612 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_612 singleton_613

private theorem singleton_614 : kallFrom (boundedSieve 434 1000 14 10) 614 1 = true :=
  kallFrom_single class_10_614

private theorem singleton_615 : kallFrom (boundedSieve 434 1000 14 10) 615 1 = true :=
  kallFrom_single class_10_615

private theorem range_614_616 : kallFrom (boundedSieve 434 1000 14 10) 614 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_614 singleton_615

private theorem range_612_616 : kallFrom (boundedSieve 434 1000 14 10) 612 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_612_614 range_614_616

private theorem range_608_616 : kallFrom (boundedSieve 434 1000 14 10) 608 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_608_612 range_612_616

private theorem singleton_616 : kallFrom (boundedSieve 434 1000 14 10) 616 1 = true :=
  kallFrom_single class_10_616

private theorem singleton_617 : kallFrom (boundedSieve 434 1000 14 10) 617 1 = true :=
  kallFrom_single class_10_617

private theorem range_616_618 : kallFrom (boundedSieve 434 1000 14 10) 616 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_616 singleton_617

private theorem singleton_618 : kallFrom (boundedSieve 434 1000 14 10) 618 1 = true :=
  kallFrom_single class_10_618

private theorem singleton_619 : kallFrom (boundedSieve 434 1000 14 10) 619 1 = true :=
  kallFrom_single class_10_619

private theorem range_618_620 : kallFrom (boundedSieve 434 1000 14 10) 618 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_618 singleton_619

private theorem range_616_620 : kallFrom (boundedSieve 434 1000 14 10) 616 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_616_618 range_618_620

private theorem singleton_620 : kallFrom (boundedSieve 434 1000 14 10) 620 1 = true :=
  kallFrom_single class_10_620

private theorem singleton_621 : kallFrom (boundedSieve 434 1000 14 10) 621 1 = true :=
  kallFrom_single class_10_621

private theorem range_620_622 : kallFrom (boundedSieve 434 1000 14 10) 620 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_620 singleton_621

private theorem singleton_622 : kallFrom (boundedSieve 434 1000 14 10) 622 1 = true :=
  kallFrom_single class_10_622

private theorem singleton_623 : kallFrom (boundedSieve 434 1000 14 10) 623 1 = true :=
  kallFrom_single class_10_623

private theorem range_622_624 : kallFrom (boundedSieve 434 1000 14 10) 622 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_622 singleton_623

private theorem range_620_624 : kallFrom (boundedSieve 434 1000 14 10) 620 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_620_622 range_622_624

private theorem range_616_624 : kallFrom (boundedSieve 434 1000 14 10) 616 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_616_620 range_620_624

private theorem range_608_624 : kallFrom (boundedSieve 434 1000 14 10) 608 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_608_616 range_616_624

theorem block_608_624 : kallFrom (boundedSieve 434 1000 14 10) 608 16 = true := range_608_624

end Collatz.Certificate
