/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1632
public import LeanPool.Collatz.Certificate.Sieve.Replay1633
public import LeanPool.Collatz.Certificate.Sieve.Replay1634
public import LeanPool.Collatz.Certificate.Sieve.Replay1635
public import LeanPool.Collatz.Certificate.Sieve.Replay1636
public import LeanPool.Collatz.Certificate.Sieve.Replay1637
public import LeanPool.Collatz.Certificate.Sieve.Replay1638
public import LeanPool.Collatz.Certificate.Sieve.Replay1639
public import LeanPool.Collatz.Certificate.Sieve.Replay1640
public import LeanPool.Collatz.Certificate.Sieve.Replay1641
public import LeanPool.Collatz.Certificate.Sieve.Replay1642
public import LeanPool.Collatz.Certificate.Sieve.Replay1643
public import LeanPool.Collatz.Certificate.Sieve.Replay1644
public import LeanPool.Collatz.Certificate.Sieve.Replay1645
public import LeanPool.Collatz.Certificate.Sieve.Replay1646
public import LeanPool.Collatz.Certificate.Sieve.Replay1647
public import LeanPool.Collatz.Certificate.Sieve.Replay1648
public import LeanPool.Collatz.Certificate.Sieve.Replay1649
public import LeanPool.Collatz.Certificate.Sieve.Replay1650
public import LeanPool.Collatz.Certificate.Sieve.Replay1651
public import LeanPool.Collatz.Certificate.Sieve.Replay1652
public import LeanPool.Collatz.Certificate.Sieve.Replay1653
public import LeanPool.Collatz.Certificate.Sieve.Replay1654
public import LeanPool.Collatz.Certificate.Sieve.Replay1655
public import LeanPool.Collatz.Certificate.Sieve.Replay1656
public import LeanPool.Collatz.Certificate.Sieve.Replay1657
public import LeanPool.Collatz.Certificate.Sieve.Replay1658
public import LeanPool.Collatz.Certificate.Sieve.Replay1659
public import LeanPool.Collatz.Certificate.Sieve.Replay1660
public import LeanPool.Collatz.Certificate.Sieve.Replay1661
public import LeanPool.Collatz.Certificate.Sieve.Replay1662
public import LeanPool.Collatz.Certificate.Sieve.Replay1663
public import LeanPool.Collatz.Certificate.Sieve.Replay1664
public import LeanPool.Collatz.Certificate.Sieve.Replay1665
public import LeanPool.Collatz.Certificate.Sieve.Replay1666
public import LeanPool.Collatz.Certificate.Sieve.Replay1667
public import LeanPool.Collatz.Certificate.Sieve.Replay1668
public import LeanPool.Collatz.Certificate.Sieve.Replay1669
public import LeanPool.Collatz.Certificate.Sieve.Replay1670
public import LeanPool.Collatz.Certificate.Sieve.Replay1671
public import LeanPool.Collatz.Certificate.Sieve.Replay1672
public import LeanPool.Collatz.Certificate.Sieve.Replay1673
public import LeanPool.Collatz.Certificate.Sieve.Replay1674
public import LeanPool.Collatz.Certificate.Sieve.Replay1675
public import LeanPool.Collatz.Certificate.Sieve.Replay1676
public import LeanPool.Collatz.Certificate.Sieve.Replay1677
public import LeanPool.Collatz.Certificate.Sieve.Replay1678
public import LeanPool.Collatz.Certificate.Sieve.Replay1679
public import LeanPool.Collatz.Certificate.Sieve.Replay1680
public import LeanPool.Collatz.Certificate.Sieve.Replay1681

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_703 :
    boundedSieve 434 1000 8 16 703 = true :=
  boundedSieve_of_children class_17_703 class_17_66239

private theorem class_16_33471 :
    boundedSieve 434 1000 8 16 33471 = true :=
  boundedSieve_of_children class_17_33471 class_17_99007

private theorem class_15_703 :
    boundedSieve 434 1000 9 15 703 = true :=
  boundedSieve_of_children class_16_703 class_16_33471

private theorem class_16_17087 :
    boundedSieve 434 1000 8 16 17087 = true :=
  boundedSieve_of_children class_17_17087 class_17_82623

private theorem class_16_49855 :
    boundedSieve 434 1000 8 16 49855 = true :=
  boundedSieve_of_children class_17_49855 class_17_115391

private theorem class_15_17087 :
    boundedSieve 434 1000 9 15 17087 = true :=
  boundedSieve_of_children class_16_17087 class_16_49855

private theorem class_14_703 :
    boundedSieve 434 1000 10 14 703 = true :=
  boundedSieve_of_children class_15_703 class_15_17087

private theorem class_16_8895 :
    boundedSieve 434 1000 8 16 8895 = true :=
  boundedSieve_of_children class_17_8895 class_17_74431

private theorem class_16_41663 :
    boundedSieve 434 1000 8 16 41663 = true :=
  boundedSieve_of_children class_17_41663 class_17_107199

private theorem class_15_8895 :
    boundedSieve 434 1000 9 15 8895 = true :=
  boundedSieve_of_children class_16_8895 class_16_41663

private theorem class_16_25279 :
    boundedSieve 434 1000 8 16 25279 = true :=
  boundedSieve_of_children class_17_25279 class_17_90815

private theorem class_15_25279 :
    boundedSieve 434 1000 9 15 25279 = true :=
  boundedSieve_of_children class_16_25279 class_16_58047

private theorem class_14_8895 :
    boundedSieve 434 1000 10 14 8895 = true :=
  boundedSieve_of_children class_15_8895 class_15_25279

private theorem class_13_703 :
    boundedSieve 434 1000 11 13 703 = true :=
  boundedSieve_of_children class_14_703 class_14_8895

private theorem class_16_53951 :
    boundedSieve 434 1000 8 16 53951 = true :=
  boundedSieve_of_children class_17_53951 class_17_119487

private theorem class_15_21183 :
    boundedSieve 434 1000 9 15 21183 = true :=
  boundedSieve_of_children class_16_21183 class_16_53951

private theorem class_14_4799 :
    boundedSieve 434 1000 10 14 4799 = true :=
  boundedSieve_of_children class_15_4799 class_15_21183

private theorem class_16_12991 :
    boundedSieve 434 1000 8 16 12991 = true :=
  boundedSieve_of_children class_17_12991 class_17_78527

private theorem class_15_12991 :
    boundedSieve 434 1000 9 15 12991 = true :=
  boundedSieve_of_children class_16_12991 class_16_45759

private theorem class_16_29375 :
    boundedSieve 434 1000 8 16 29375 = true :=
  boundedSieve_of_children class_17_29375 class_17_94911

private theorem class_16_62143 :
    boundedSieve 434 1000 8 16 62143 = true :=
  boundedSieve_of_children class_17_62143 class_17_127679

private theorem class_15_29375 :
    boundedSieve 434 1000 9 15 29375 = true :=
  boundedSieve_of_children class_16_29375 class_16_62143

private theorem class_14_12991 :
    boundedSieve 434 1000 10 14 12991 = true :=
  boundedSieve_of_children class_15_12991 class_15_29375

private theorem class_13_4799 :
    boundedSieve 434 1000 11 13 4799 = true :=
  boundedSieve_of_children class_14_4799 class_14_12991

private theorem class_12_703 :
    boundedSieve 434 1000 12 12 703 = true :=
  boundedSieve_of_children class_13_703 class_13_4799

private theorem class_16_2751 :
    boundedSieve 434 1000 8 16 2751 = true :=
  boundedSieve_of_children class_17_2751 class_17_68287

private theorem class_15_2751 :
    boundedSieve 434 1000 9 15 2751 = true :=
  boundedSieve_of_children class_16_2751 class_16_35519

private theorem class_14_2751 :
    boundedSieve 434 1000 10 14 2751 = true :=
  boundedSieve_of_children class_15_2751 class_15_19135

private theorem class_16_10943 :
    boundedSieve 434 1000 8 16 10943 = true :=
  boundedSieve_of_children class_17_10943 class_17_76479

private theorem class_16_43711 :
    boundedSieve 434 1000 8 16 43711 = true :=
  boundedSieve_of_children class_17_43711 class_17_109247

private theorem class_15_10943 :
    boundedSieve 434 1000 9 15 10943 = true :=
  boundedSieve_of_children class_16_10943 class_16_43711

private theorem class_16_27327 :
    boundedSieve 434 1000 8 16 27327 = true :=
  boundedSieve_of_children class_17_27327 class_17_92863

private theorem class_15_27327 :
    boundedSieve 434 1000 9 15 27327 = true :=
  boundedSieve_of_children class_16_27327 class_16_60095

private theorem class_14_10943 :
    boundedSieve 434 1000 10 14 10943 = true :=
  boundedSieve_of_children class_15_10943 class_15_27327

private theorem class_13_2751 :
    boundedSieve 434 1000 11 13 2751 = true :=
  boundedSieve_of_children class_14_2751 class_14_10943

private theorem class_16_31423 :
    boundedSieve 434 1000 8 16 31423 = true :=
  boundedSieve_of_children class_17_31423 class_17_96959

private theorem class_15_31423 :
    boundedSieve 434 1000 9 15 31423 = true :=
  boundedSieve_of_children class_16_31423 class_16_64191

private theorem class_14_15039 :
    boundedSieve 434 1000 10 14 15039 = true :=
  boundedSieve_of_children class_15_15039 class_15_31423

private theorem class_13_6847 :
    boundedSieve 434 1000 11 13 6847 = true :=
  boundedSieve_of_children class_14_6847 class_14_15039

private theorem class_12_2751 :
    boundedSieve 434 1000 12 12 2751 = true :=
  boundedSieve_of_children class_13_2751 class_13_6847

private theorem class_11_703 :
    boundedSieve 434 1000 13 11 703 = true :=
  boundedSieve_of_children class_12_703 class_12_2751

private theorem class_16_63167 :
    boundedSieve 434 1000 8 16 63167 = true :=
  boundedSieve_of_children class_17_63167 class_17_128703

private theorem class_15_30399 :
    boundedSieve 434 1000 9 15 30399 = true :=
  boundedSieve_of_children class_16_30399 class_16_63167

private theorem class_14_14015 :
    boundedSieve 434 1000 10 14 14015 = true :=
  boundedSieve_of_children class_15_14015 class_15_30399

private theorem class_13_5823 :
    boundedSieve 434 1000 11 13 5823 = true :=
  boundedSieve_of_children class_14_5823 class_14_14015

private theorem class_12_1727 :
    boundedSieve 434 1000 12 12 1727 = true :=
  boundedSieve_of_children class_13_1727 class_13_5823

private theorem class_16_20159 :
    boundedSieve 434 1000 8 16 20159 = true :=
  boundedSieve_of_children class_17_20159 class_17_85695

private theorem class_15_20159 :
    boundedSieve 434 1000 9 15 20159 = true :=
  boundedSieve_of_children class_16_20159 class_16_52927

private theorem class_14_3775 :
    boundedSieve 434 1000 10 14 3775 = true :=
  boundedSieve_of_children class_15_3775 class_15_20159

private theorem class_13_3775 :
    boundedSieve 434 1000 11 13 3775 = true :=
  boundedSieve_of_children class_14_3775 class_14_11967

private theorem class_16_57023 :
    boundedSieve 434 1000 8 16 57023 = true :=
  boundedSieve_of_children class_17_57023 class_17_122559

private theorem class_15_24255 :
    boundedSieve 434 1000 9 15 24255 = true :=
  boundedSieve_of_children class_16_24255 class_16_57023

private theorem class_14_7871 :
    boundedSieve 434 1000 10 14 7871 = true :=
  boundedSieve_of_children class_15_7871 class_15_24255

private theorem class_16_16063 :
    boundedSieve 434 1000 8 16 16063 = true :=
  boundedSieve_of_children class_17_16063 class_17_81599

private theorem class_15_16063 :
    boundedSieve 434 1000 9 15 16063 = true :=
  boundedSieve_of_children class_16_16063 class_16_48831

private theorem class_16_32447 :
    boundedSieve 434 1000 8 16 32447 = true :=
  boundedSieve_of_children class_17_32447 class_17_97983

private theorem class_16_65215 :
    boundedSieve 434 1000 8 16 65215 = true :=
  boundedSieve_of_children class_17_65215 class_17_130751

private theorem class_15_32447 :
    boundedSieve 434 1000 9 15 32447 = true :=
  boundedSieve_of_children class_16_32447 class_16_65215

private theorem class_14_16063 :
    boundedSieve 434 1000 10 14 16063 = true :=
  boundedSieve_of_children class_15_16063 class_15_32447

private theorem class_13_7871 :
    boundedSieve 434 1000 11 13 7871 = true :=
  boundedSieve_of_children class_14_7871 class_14_16063

private theorem class_12_3775 :
    boundedSieve 434 1000 12 12 3775 = true :=
  boundedSieve_of_children class_13_3775 class_13_7871

private theorem class_11_1727 :
    boundedSieve 434 1000 13 11 1727 = true :=
  boundedSieve_of_children class_12_1727 class_12_3775

private theorem class_10_703 :
    boundedSieve 434 1000 14 10 703 = true :=
  boundedSieve_of_children class_11_703 class_11_1727

private theorem singleton_688 : kallFrom (boundedSieve 434 1000 14 10) 688 1 = true :=
  kallFrom_single class_10_688

private theorem singleton_689 : kallFrom (boundedSieve 434 1000 14 10) 689 1 = true :=
  kallFrom_single class_10_689

private theorem range_688_690 : kallFrom (boundedSieve 434 1000 14 10) 688 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_688 singleton_689

private theorem singleton_690 : kallFrom (boundedSieve 434 1000 14 10) 690 1 = true :=
  kallFrom_single class_10_690

private theorem singleton_691 : kallFrom (boundedSieve 434 1000 14 10) 691 1 = true :=
  kallFrom_single class_10_691

private theorem range_690_692 : kallFrom (boundedSieve 434 1000 14 10) 690 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_690 singleton_691

private theorem range_688_692 : kallFrom (boundedSieve 434 1000 14 10) 688 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_688_690 range_690_692

private theorem singleton_692 : kallFrom (boundedSieve 434 1000 14 10) 692 1 = true :=
  kallFrom_single class_10_692

private theorem singleton_693 : kallFrom (boundedSieve 434 1000 14 10) 693 1 = true :=
  kallFrom_single class_10_693

private theorem range_692_694 : kallFrom (boundedSieve 434 1000 14 10) 692 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_692 singleton_693

private theorem singleton_694 : kallFrom (boundedSieve 434 1000 14 10) 694 1 = true :=
  kallFrom_single class_10_694

private theorem singleton_695 : kallFrom (boundedSieve 434 1000 14 10) 695 1 = true :=
  kallFrom_single class_10_695

private theorem range_694_696 : kallFrom (boundedSieve 434 1000 14 10) 694 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_694 singleton_695

private theorem range_692_696 : kallFrom (boundedSieve 434 1000 14 10) 692 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_692_694 range_694_696

private theorem range_688_696 : kallFrom (boundedSieve 434 1000 14 10) 688 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_688_692 range_692_696

private theorem singleton_696 : kallFrom (boundedSieve 434 1000 14 10) 696 1 = true :=
  kallFrom_single class_10_696

private theorem singleton_697 : kallFrom (boundedSieve 434 1000 14 10) 697 1 = true :=
  kallFrom_single class_10_697

private theorem range_696_698 : kallFrom (boundedSieve 434 1000 14 10) 696 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_696 singleton_697

private theorem singleton_698 : kallFrom (boundedSieve 434 1000 14 10) 698 1 = true :=
  kallFrom_single class_10_698

private theorem singleton_699 : kallFrom (boundedSieve 434 1000 14 10) 699 1 = true :=
  kallFrom_single class_10_699

private theorem range_698_700 : kallFrom (boundedSieve 434 1000 14 10) 698 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_698 singleton_699

private theorem range_696_700 : kallFrom (boundedSieve 434 1000 14 10) 696 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_696_698 range_698_700

private theorem singleton_700 : kallFrom (boundedSieve 434 1000 14 10) 700 1 = true :=
  kallFrom_single class_10_700

private theorem singleton_701 : kallFrom (boundedSieve 434 1000 14 10) 701 1 = true :=
  kallFrom_single class_10_701

private theorem range_700_702 : kallFrom (boundedSieve 434 1000 14 10) 700 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_700 singleton_701

private theorem singleton_702 : kallFrom (boundedSieve 434 1000 14 10) 702 1 = true :=
  kallFrom_single class_10_702

private theorem singleton_703 : kallFrom (boundedSieve 434 1000 14 10) 703 1 = true :=
  kallFrom_single class_10_703

private theorem range_702_704 : kallFrom (boundedSieve 434 1000 14 10) 702 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_702 singleton_703

private theorem range_700_704 : kallFrom (boundedSieve 434 1000 14 10) 700 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_700_702 range_702_704

private theorem range_696_704 : kallFrom (boundedSieve 434 1000 14 10) 696 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_696_700 range_700_704

private theorem range_688_704 : kallFrom (boundedSieve 434 1000 14 10) 688 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_688_696 range_696_704

theorem block_688_704 : kallFrom (boundedSieve 434 1000 14 10) 688 16 = true := range_688_704

end Collatz.Certificate
