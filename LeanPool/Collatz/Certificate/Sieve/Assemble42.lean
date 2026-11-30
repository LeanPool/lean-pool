/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1613
public import LeanPool.Collatz.Certificate.Sieve.Replay1614
public import LeanPool.Collatz.Certificate.Sieve.Replay1615
public import LeanPool.Collatz.Certificate.Sieve.Replay1616
public import LeanPool.Collatz.Certificate.Sieve.Replay1617
public import LeanPool.Collatz.Certificate.Sieve.Replay1618
public import LeanPool.Collatz.Certificate.Sieve.Replay1619
public import LeanPool.Collatz.Certificate.Sieve.Replay1620
public import LeanPool.Collatz.Certificate.Sieve.Replay1621
public import LeanPool.Collatz.Certificate.Sieve.Replay1622
public import LeanPool.Collatz.Certificate.Sieve.Replay1623
public import LeanPool.Collatz.Certificate.Sieve.Replay1624
public import LeanPool.Collatz.Certificate.Sieve.Replay1625
public import LeanPool.Collatz.Certificate.Sieve.Replay1626
public import LeanPool.Collatz.Certificate.Sieve.Replay1627
public import LeanPool.Collatz.Certificate.Sieve.Replay1628
public import LeanPool.Collatz.Certificate.Sieve.Replay1629
public import LeanPool.Collatz.Certificate.Sieve.Replay1630
public import LeanPool.Collatz.Certificate.Sieve.Replay1631
public import LeanPool.Collatz.Certificate.Sieve.Replay1632

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_53927 :
    boundedSieve 434 1000 8 16 53927 = true :=
  boundedSieve_of_children class_17_53927 class_17_119463

private theorem class_15_21159 :
    boundedSieve 434 1000 9 15 21159 = true :=
  boundedSieve_of_children class_16_21159 class_16_53927

private theorem class_14_4775 :
    boundedSieve 434 1000 10 14 4775 = true :=
  boundedSieve_of_children class_15_4775 class_15_21159

private theorem class_13_4775 :
    boundedSieve 434 1000 11 13 4775 = true :=
  boundedSieve_of_children class_14_4775 class_14_12967

private theorem class_12_679 :
    boundedSieve 434 1000 12 12 679 = true :=
  boundedSieve_of_children class_13_679 class_13_4775

private theorem class_16_10919 :
    boundedSieve 434 1000 8 16 10919 = true :=
  boundedSieve_of_children class_17_10919 class_17_76455

private theorem class_15_10919 :
    boundedSieve 434 1000 9 15 10919 = true :=
  boundedSieve_of_children class_16_10919 class_16_43687

private theorem class_14_10919 :
    boundedSieve 434 1000 10 14 10919 = true :=
  boundedSieve_of_children class_15_10919 class_15_27303

private theorem class_13_2727 :
    boundedSieve 434 1000 11 13 2727 = true :=
  boundedSieve_of_children class_14_2727 class_14_10919

private theorem class_16_6823 :
    boundedSieve 434 1000 8 16 6823 = true :=
  boundedSieve_of_children class_17_6823 class_17_72359

private theorem class_15_6823 :
    boundedSieve 434 1000 9 15 6823 = true :=
  boundedSieve_of_children class_16_6823 class_16_39591

private theorem class_16_23207 :
    boundedSieve 434 1000 8 16 23207 = true :=
  boundedSieve_of_children class_17_23207 class_17_88743

private theorem class_16_55975 :
    boundedSieve 434 1000 8 16 55975 = true :=
  boundedSieve_of_children class_17_55975 class_17_121511

private theorem class_15_23207 :
    boundedSieve 434 1000 9 15 23207 = true :=
  boundedSieve_of_children class_16_23207 class_16_55975

private theorem class_14_6823 :
    boundedSieve 434 1000 10 14 6823 = true :=
  boundedSieve_of_children class_15_6823 class_15_23207

private theorem class_16_47783 :
    boundedSieve 434 1000 8 16 47783 = true :=
  boundedSieve_of_children class_17_47783 class_17_113319

private theorem class_15_15015 :
    boundedSieve 434 1000 9 15 15015 = true :=
  boundedSieve_of_children class_16_15015 class_16_47783

private theorem class_14_15015 :
    boundedSieve 434 1000 10 14 15015 = true :=
  boundedSieve_of_children class_15_15015 class_15_31399

private theorem class_13_6823 :
    boundedSieve 434 1000 11 13 6823 = true :=
  boundedSieve_of_children class_14_6823 class_14_15015

private theorem class_12_2727 :
    boundedSieve 434 1000 12 12 2727 = true :=
  boundedSieve_of_children class_13_2727 class_13_6823

private theorem class_11_679 :
    boundedSieve 434 1000 13 11 679 = true :=
  boundedSieve_of_children class_12_679 class_12_2727

private theorem class_16_20135 :
    boundedSieve 434 1000 8 16 20135 = true :=
  boundedSieve_of_children class_17_20135 class_17_85671

private theorem class_15_20135 :
    boundedSieve 434 1000 9 15 20135 = true :=
  boundedSieve_of_children class_16_20135 class_16_52903

private theorem class_14_3751 :
    boundedSieve 434 1000 10 14 3751 = true :=
  boundedSieve_of_children class_15_3751 class_15_20135

private theorem class_13_3751 :
    boundedSieve 434 1000 11 13 3751 = true :=
  boundedSieve_of_children class_14_3751 class_14_11943

private theorem class_12_3751 :
    boundedSieve 434 1000 12 12 3751 = true :=
  boundedSieve_of_children class_13_3751 class_13_7847

private theorem class_11_1703 :
    boundedSieve 434 1000 13 11 1703 = true :=
  boundedSieve_of_children class_12_1703 class_12_3751

private theorem class_10_679 :
    boundedSieve 434 1000 14 10 679 = true :=
  boundedSieve_of_children class_11_679 class_11_1703

private theorem singleton_672 : kallFrom (boundedSieve 434 1000 14 10) 672 1 = true :=
  kallFrom_single class_10_672

private theorem singleton_673 : kallFrom (boundedSieve 434 1000 14 10) 673 1 = true :=
  kallFrom_single class_10_673

private theorem range_672_674 : kallFrom (boundedSieve 434 1000 14 10) 672 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_672 singleton_673

private theorem singleton_674 : kallFrom (boundedSieve 434 1000 14 10) 674 1 = true :=
  kallFrom_single class_10_674

private theorem singleton_675 : kallFrom (boundedSieve 434 1000 14 10) 675 1 = true :=
  kallFrom_single class_10_675

private theorem range_674_676 : kallFrom (boundedSieve 434 1000 14 10) 674 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_674 singleton_675

private theorem range_672_676 : kallFrom (boundedSieve 434 1000 14 10) 672 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_672_674 range_674_676

private theorem singleton_676 : kallFrom (boundedSieve 434 1000 14 10) 676 1 = true :=
  kallFrom_single class_10_676

private theorem singleton_677 : kallFrom (boundedSieve 434 1000 14 10) 677 1 = true :=
  kallFrom_single class_10_677

private theorem range_676_678 : kallFrom (boundedSieve 434 1000 14 10) 676 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_676 singleton_677

private theorem singleton_678 : kallFrom (boundedSieve 434 1000 14 10) 678 1 = true :=
  kallFrom_single class_10_678

private theorem singleton_679 : kallFrom (boundedSieve 434 1000 14 10) 679 1 = true :=
  kallFrom_single class_10_679

private theorem range_678_680 : kallFrom (boundedSieve 434 1000 14 10) 678 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_678 singleton_679

private theorem range_676_680 : kallFrom (boundedSieve 434 1000 14 10) 676 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_676_678 range_678_680

private theorem range_672_680 : kallFrom (boundedSieve 434 1000 14 10) 672 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_672_676 range_676_680

private theorem singleton_680 : kallFrom (boundedSieve 434 1000 14 10) 680 1 = true :=
  kallFrom_single class_10_680

private theorem singleton_681 : kallFrom (boundedSieve 434 1000 14 10) 681 1 = true :=
  kallFrom_single class_10_681

private theorem range_680_682 : kallFrom (boundedSieve 434 1000 14 10) 680 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_680 singleton_681

private theorem singleton_682 : kallFrom (boundedSieve 434 1000 14 10) 682 1 = true :=
  kallFrom_single class_10_682

private theorem singleton_683 : kallFrom (boundedSieve 434 1000 14 10) 683 1 = true :=
  kallFrom_single class_10_683

private theorem range_682_684 : kallFrom (boundedSieve 434 1000 14 10) 682 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_682 singleton_683

private theorem range_680_684 : kallFrom (boundedSieve 434 1000 14 10) 680 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_680_682 range_682_684

private theorem singleton_684 : kallFrom (boundedSieve 434 1000 14 10) 684 1 = true :=
  kallFrom_single class_10_684

private theorem singleton_685 : kallFrom (boundedSieve 434 1000 14 10) 685 1 = true :=
  kallFrom_single class_10_685

private theorem range_684_686 : kallFrom (boundedSieve 434 1000 14 10) 684 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_684 singleton_685

private theorem singleton_686 : kallFrom (boundedSieve 434 1000 14 10) 686 1 = true :=
  kallFrom_single class_10_686

private theorem singleton_687 : kallFrom (boundedSieve 434 1000 14 10) 687 1 = true :=
  kallFrom_single class_10_687

private theorem range_686_688 : kallFrom (boundedSieve 434 1000 14 10) 686 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_686 singleton_687

private theorem range_684_688 : kallFrom (boundedSieve 434 1000 14 10) 684 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_684_686 range_686_688

private theorem range_680_688 : kallFrom (boundedSieve 434 1000 14 10) 680 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_680_684 range_684_688

private theorem range_672_688 : kallFrom (boundedSieve 434 1000 14 10) 672 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_672_680 range_680_688

theorem block_672_688 : kallFrom (boundedSieve 434 1000 14 10) 672 16 = true := range_672_688

end Collatz.Certificate
