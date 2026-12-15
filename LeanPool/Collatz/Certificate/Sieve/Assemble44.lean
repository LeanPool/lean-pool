/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1681
public import LeanPool.Collatz.Certificate.Sieve.Replay1682
public import LeanPool.Collatz.Certificate.Sieve.Replay1683
public import LeanPool.Collatz.Certificate.Sieve.Replay1684
public import LeanPool.Collatz.Certificate.Sieve.Replay1685
public import LeanPool.Collatz.Certificate.Sieve.Replay1686
public import LeanPool.Collatz.Certificate.Sieve.Replay1687
public import LeanPool.Collatz.Certificate.Sieve.Replay1688
public import LeanPool.Collatz.Certificate.Sieve.Replay1689
public import LeanPool.Collatz.Certificate.Sieve.Replay1690
public import LeanPool.Collatz.Certificate.Sieve.Replay1691
public import LeanPool.Collatz.Certificate.Sieve.Replay1692
public import LeanPool.Collatz.Certificate.Sieve.Replay1693
public import LeanPool.Collatz.Certificate.Sieve.Replay1694
public import LeanPool.Collatz.Certificate.Sieve.Replay1695
public import LeanPool.Collatz.Certificate.Sieve.Replay1696
public import LeanPool.Collatz.Certificate.Sieve.Replay1697
public import LeanPool.Collatz.Certificate.Sieve.Replay1698
public import LeanPool.Collatz.Certificate.Sieve.Replay1699
public import LeanPool.Collatz.Certificate.Sieve.Replay1700
public import LeanPool.Collatz.Certificate.Sieve.Replay1701
public import LeanPool.Collatz.Certificate.Sieve.Replay1702
public import LeanPool.Collatz.Certificate.Sieve.Replay1703
public import LeanPool.Collatz.Certificate.Sieve.Replay1704
public import LeanPool.Collatz.Certificate.Sieve.Replay1705
public import LeanPool.Collatz.Certificate.Sieve.Replay1706
public import LeanPool.Collatz.Certificate.Sieve.Replay1707
public import LeanPool.Collatz.Certificate.Sieve.Replay1708
public import LeanPool.Collatz.Certificate.Sieve.Replay1709
public import LeanPool.Collatz.Certificate.Sieve.Replay1710
public import LeanPool.Collatz.Certificate.Sieve.Replay1711
public import LeanPool.Collatz.Certificate.Sieve.Replay1712
public import LeanPool.Collatz.Certificate.Sieve.Replay1713
public import LeanPool.Collatz.Certificate.Sieve.Replay1714
public import LeanPool.Collatz.Certificate.Sieve.Replay1715
public import LeanPool.Collatz.Certificate.Sieve.Replay1716
public import LeanPool.Collatz.Certificate.Sieve.Replay1717
public import LeanPool.Collatz.Certificate.Sieve.Replay1718
public import LeanPool.Collatz.Certificate.Sieve.Replay1719
public import LeanPool.Collatz.Certificate.Sieve.Replay1720
public import LeanPool.Collatz.Certificate.Sieve.Replay1721
public import LeanPool.Collatz.Certificate.Sieve.Replay1722
public import LeanPool.Collatz.Certificate.Sieve.Replay1723
public import LeanPool.Collatz.Certificate.Sieve.Replay1724
public import LeanPool.Collatz.Certificate.Sieve.Replay1725
public import LeanPool.Collatz.Certificate.Sieve.Replay1726
public import LeanPool.Collatz.Certificate.Sieve.Replay1727

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_53967 :
    boundedSieve 434 1000 8 16 53967 = true :=
  boundedSieve_of_children class_17_53967 class_17_119503

private theorem class_15_21199 :
    boundedSieve 434 1000 9 15 21199 = true :=
  boundedSieve_of_children class_16_21199 class_16_53967

private theorem class_14_4815 :
    boundedSieve 434 1000 10 14 4815 = true :=
  boundedSieve_of_children class_15_4815 class_15_21199

private theorem class_13_4815 :
    boundedSieve 434 1000 11 13 4815 = true :=
  boundedSieve_of_children class_14_4815 class_14_13007

private theorem class_12_719 :
    boundedSieve 434 1000 12 12 719 = true :=
  boundedSieve_of_children class_13_719 class_13_4815

private theorem class_16_10959 :
    boundedSieve 434 1000 8 16 10959 = true :=
  boundedSieve_of_children class_17_10959 class_17_76495

private theorem class_15_10959 :
    boundedSieve 434 1000 9 15 10959 = true :=
  boundedSieve_of_children class_16_10959 class_16_43727

private theorem class_14_10959 :
    boundedSieve 434 1000 10 14 10959 = true :=
  boundedSieve_of_children class_15_10959 class_15_27343

private theorem class_13_2767 :
    boundedSieve 434 1000 11 13 2767 = true :=
  boundedSieve_of_children class_14_2767 class_14_10959

private theorem class_16_6863 :
    boundedSieve 434 1000 8 16 6863 = true :=
  boundedSieve_of_children class_17_6863 class_17_72399

private theorem class_15_6863 :
    boundedSieve 434 1000 9 15 6863 = true :=
  boundedSieve_of_children class_16_6863 class_16_39631

private theorem class_16_23247 :
    boundedSieve 434 1000 8 16 23247 = true :=
  boundedSieve_of_children class_17_23247 class_17_88783

private theorem class_16_56015 :
    boundedSieve 434 1000 8 16 56015 = true :=
  boundedSieve_of_children class_17_56015 class_17_121551

private theorem class_15_23247 :
    boundedSieve 434 1000 9 15 23247 = true :=
  boundedSieve_of_children class_16_23247 class_16_56015

private theorem class_14_6863 :
    boundedSieve 434 1000 10 14 6863 = true :=
  boundedSieve_of_children class_15_6863 class_15_23247

private theorem class_16_47823 :
    boundedSieve 434 1000 8 16 47823 = true :=
  boundedSieve_of_children class_17_47823 class_17_113359

private theorem class_15_15055 :
    boundedSieve 434 1000 9 15 15055 = true :=
  boundedSieve_of_children class_16_15055 class_16_47823

private theorem class_14_15055 :
    boundedSieve 434 1000 10 14 15055 = true :=
  boundedSieve_of_children class_15_15055 class_15_31439

private theorem class_13_6863 :
    boundedSieve 434 1000 11 13 6863 = true :=
  boundedSieve_of_children class_14_6863 class_14_15055

private theorem class_12_2767 :
    boundedSieve 434 1000 12 12 2767 = true :=
  boundedSieve_of_children class_13_2767 class_13_6863

private theorem class_11_719 :
    boundedSieve 434 1000 13 11 719 = true :=
  boundedSieve_of_children class_12_719 class_12_2767

private theorem class_16_1743 :
    boundedSieve 434 1000 8 16 1743 = true :=
  boundedSieve_of_children class_17_1743 class_17_67279

private theorem class_16_34511 :
    boundedSieve 434 1000 8 16 34511 = true :=
  boundedSieve_of_children class_17_34511 class_17_100047

private theorem class_15_1743 :
    boundedSieve 434 1000 9 15 1743 = true :=
  boundedSieve_of_children class_16_1743 class_16_34511

private theorem class_16_18127 :
    boundedSieve 434 1000 8 16 18127 = true :=
  boundedSieve_of_children class_17_18127 class_17_83663

private theorem class_15_18127 :
    boundedSieve 434 1000 9 15 18127 = true :=
  boundedSieve_of_children class_16_18127 class_16_50895

private theorem class_14_1743 :
    boundedSieve 434 1000 10 14 1743 = true :=
  boundedSieve_of_children class_15_1743 class_15_18127

private theorem class_16_59087 :
    boundedSieve 434 1000 8 16 59087 = true :=
  boundedSieve_of_children class_17_59087 class_17_124623

private theorem class_15_26319 :
    boundedSieve 434 1000 9 15 26319 = true :=
  boundedSieve_of_children class_16_26319 class_16_59087

private theorem class_14_9935 :
    boundedSieve 434 1000 10 14 9935 = true :=
  boundedSieve_of_children class_15_9935 class_15_26319

private theorem class_13_1743 :
    boundedSieve 434 1000 11 13 1743 = true :=
  boundedSieve_of_children class_14_1743 class_14_9935

private theorem class_16_22223 :
    boundedSieve 434 1000 8 16 22223 = true :=
  boundedSieve_of_children class_17_22223 class_17_87759

private theorem class_15_22223 :
    boundedSieve 434 1000 9 15 22223 = true :=
  boundedSieve_of_children class_16_22223 class_16_54991

private theorem class_14_5839 :
    boundedSieve 434 1000 10 14 5839 = true :=
  boundedSieve_of_children class_15_5839 class_15_22223

private theorem class_13_5839 :
    boundedSieve 434 1000 11 13 5839 = true :=
  boundedSieve_of_children class_14_5839 class_14_14031

private theorem class_12_1743 :
    boundedSieve 434 1000 12 12 1743 = true :=
  boundedSieve_of_children class_13_1743 class_13_5839

private theorem class_16_3791 :
    boundedSieve 434 1000 8 16 3791 = true :=
  boundedSieve_of_children class_17_3791 class_17_69327

private theorem class_15_3791 :
    boundedSieve 434 1000 9 15 3791 = true :=
  boundedSieve_of_children class_16_3791 class_16_36559

private theorem class_16_20175 :
    boundedSieve 434 1000 8 16 20175 = true :=
  boundedSieve_of_children class_17_20175 class_17_85711

private theorem class_16_52943 :
    boundedSieve 434 1000 8 16 52943 = true :=
  boundedSieve_of_children class_17_52943 class_17_118479

private theorem class_15_20175 :
    boundedSieve 434 1000 9 15 20175 = true :=
  boundedSieve_of_children class_16_20175 class_16_52943

private theorem class_14_3791 :
    boundedSieve 434 1000 10 14 3791 = true :=
  boundedSieve_of_children class_15_3791 class_15_20175

private theorem class_16_44751 :
    boundedSieve 434 1000 8 16 44751 = true :=
  boundedSieve_of_children class_17_44751 class_17_110287

private theorem class_15_11983 :
    boundedSieve 434 1000 9 15 11983 = true :=
  boundedSieve_of_children class_16_11983 class_16_44751

private theorem class_14_11983 :
    boundedSieve 434 1000 10 14 11983 = true :=
  boundedSieve_of_children class_15_11983 class_15_28367

private theorem class_13_3791 :
    boundedSieve 434 1000 11 13 3791 = true :=
  boundedSieve_of_children class_14_3791 class_14_11983

private theorem class_16_7887 :
    boundedSieve 434 1000 8 16 7887 = true :=
  boundedSieve_of_children class_17_7887 class_17_73423

private theorem class_16_40655 :
    boundedSieve 434 1000 8 16 40655 = true :=
  boundedSieve_of_children class_17_40655 class_17_106191

private theorem class_15_7887 :
    boundedSieve 434 1000 9 15 7887 = true :=
  boundedSieve_of_children class_16_7887 class_16_40655

private theorem class_16_24271 :
    boundedSieve 434 1000 8 16 24271 = true :=
  boundedSieve_of_children class_17_24271 class_17_89807

private theorem class_16_57039 :
    boundedSieve 434 1000 8 16 57039 = true :=
  boundedSieve_of_children class_17_57039 class_17_122575

private theorem class_15_24271 :
    boundedSieve 434 1000 9 15 24271 = true :=
  boundedSieve_of_children class_16_24271 class_16_57039

private theorem class_14_7887 :
    boundedSieve 434 1000 10 14 7887 = true :=
  boundedSieve_of_children class_15_7887 class_15_24271

private theorem class_16_16079 :
    boundedSieve 434 1000 8 16 16079 = true :=
  boundedSieve_of_children class_17_16079 class_17_81615

private theorem class_15_16079 :
    boundedSieve 434 1000 9 15 16079 = true :=
  boundedSieve_of_children class_16_16079 class_16_48847

private theorem class_16_32463 :
    boundedSieve 434 1000 8 16 32463 = true :=
  boundedSieve_of_children class_17_32463 class_17_97999

private theorem class_16_65231 :
    boundedSieve 434 1000 8 16 65231 = true :=
  boundedSieve_of_children class_17_65231 class_17_130767

private theorem class_15_32463 :
    boundedSieve 434 1000 9 15 32463 = true :=
  boundedSieve_of_children class_16_32463 class_16_65231

private theorem class_14_16079 :
    boundedSieve 434 1000 10 14 16079 = true :=
  boundedSieve_of_children class_15_16079 class_15_32463

private theorem class_13_7887 :
    boundedSieve 434 1000 11 13 7887 = true :=
  boundedSieve_of_children class_14_7887 class_14_16079

private theorem class_12_3791 :
    boundedSieve 434 1000 12 12 3791 = true :=
  boundedSieve_of_children class_13_3791 class_13_7887

private theorem class_11_1743 :
    boundedSieve 434 1000 13 11 1743 = true :=
  boundedSieve_of_children class_12_1743 class_12_3791

private theorem class_10_719 :
    boundedSieve 434 1000 14 10 719 = true :=
  boundedSieve_of_children class_11_719 class_11_1743

private theorem singleton_704 : kallFrom (boundedSieve 434 1000 14 10) 704 1 = true :=
  kallFrom_single class_10_704

private theorem singleton_705 : kallFrom (boundedSieve 434 1000 14 10) 705 1 = true :=
  kallFrom_single class_10_705

private theorem range_704_706 : kallFrom (boundedSieve 434 1000 14 10) 704 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_704 singleton_705

private theorem singleton_706 : kallFrom (boundedSieve 434 1000 14 10) 706 1 = true :=
  kallFrom_single class_10_706

private theorem singleton_707 : kallFrom (boundedSieve 434 1000 14 10) 707 1 = true :=
  kallFrom_single class_10_707

private theorem range_706_708 : kallFrom (boundedSieve 434 1000 14 10) 706 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_706 singleton_707

private theorem range_704_708 : kallFrom (boundedSieve 434 1000 14 10) 704 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_704_706 range_706_708

private theorem singleton_708 : kallFrom (boundedSieve 434 1000 14 10) 708 1 = true :=
  kallFrom_single class_10_708

private theorem singleton_709 : kallFrom (boundedSieve 434 1000 14 10) 709 1 = true :=
  kallFrom_single class_10_709

private theorem range_708_710 : kallFrom (boundedSieve 434 1000 14 10) 708 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_708 singleton_709

private theorem singleton_710 : kallFrom (boundedSieve 434 1000 14 10) 710 1 = true :=
  kallFrom_single class_10_710

private theorem singleton_711 : kallFrom (boundedSieve 434 1000 14 10) 711 1 = true :=
  kallFrom_single class_10_711

private theorem range_710_712 : kallFrom (boundedSieve 434 1000 14 10) 710 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_710 singleton_711

private theorem range_708_712 : kallFrom (boundedSieve 434 1000 14 10) 708 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_708_710 range_710_712

private theorem range_704_712 : kallFrom (boundedSieve 434 1000 14 10) 704 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_704_708 range_708_712

private theorem singleton_712 : kallFrom (boundedSieve 434 1000 14 10) 712 1 = true :=
  kallFrom_single class_10_712

private theorem singleton_713 : kallFrom (boundedSieve 434 1000 14 10) 713 1 = true :=
  kallFrom_single class_10_713

private theorem range_712_714 : kallFrom (boundedSieve 434 1000 14 10) 712 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_712 singleton_713

private theorem singleton_714 : kallFrom (boundedSieve 434 1000 14 10) 714 1 = true :=
  kallFrom_single class_10_714

private theorem singleton_715 : kallFrom (boundedSieve 434 1000 14 10) 715 1 = true :=
  kallFrom_single class_10_715

private theorem range_714_716 : kallFrom (boundedSieve 434 1000 14 10) 714 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_714 singleton_715

private theorem range_712_716 : kallFrom (boundedSieve 434 1000 14 10) 712 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_712_714 range_714_716

private theorem singleton_716 : kallFrom (boundedSieve 434 1000 14 10) 716 1 = true :=
  kallFrom_single class_10_716

private theorem singleton_717 : kallFrom (boundedSieve 434 1000 14 10) 717 1 = true :=
  kallFrom_single class_10_717

private theorem range_716_718 : kallFrom (boundedSieve 434 1000 14 10) 716 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_716 singleton_717

private theorem singleton_718 : kallFrom (boundedSieve 434 1000 14 10) 718 1 = true :=
  kallFrom_single class_10_718

private theorem singleton_719 : kallFrom (boundedSieve 434 1000 14 10) 719 1 = true :=
  kallFrom_single class_10_719

private theorem range_718_720 : kallFrom (boundedSieve 434 1000 14 10) 718 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_718 singleton_719

private theorem range_716_720 : kallFrom (boundedSieve 434 1000 14 10) 716 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_716_718 range_718_720

private theorem range_712_720 : kallFrom (boundedSieve 434 1000 14 10) 712 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_712_716 range_716_720

private theorem range_704_720 : kallFrom (boundedSieve 434 1000 14 10) 704 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_704_712 range_712_720

theorem block_704_720 : kallFrom (boundedSieve 434 1000 14 10) 704 16 = true := range_704_720

end Collatz.Certificate
