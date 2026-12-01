/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1727
public import LeanPool.Collatz.Certificate.Sieve.Replay1728
public import LeanPool.Collatz.Certificate.Sieve.Replay1729
public import LeanPool.Collatz.Certificate.Sieve.Replay1730
public import LeanPool.Collatz.Certificate.Sieve.Replay1731
public import LeanPool.Collatz.Certificate.Sieve.Replay1732
public import LeanPool.Collatz.Certificate.Sieve.Replay1733
public import LeanPool.Collatz.Certificate.Sieve.Replay1734
public import LeanPool.Collatz.Certificate.Sieve.Replay1735
public import LeanPool.Collatz.Certificate.Sieve.Replay1736
public import LeanPool.Collatz.Certificate.Sieve.Replay1737
public import LeanPool.Collatz.Certificate.Sieve.Replay1738
public import LeanPool.Collatz.Certificate.Sieve.Replay1739
public import LeanPool.Collatz.Certificate.Sieve.Replay1740
public import LeanPool.Collatz.Certificate.Sieve.Replay1741
public import LeanPool.Collatz.Certificate.Sieve.Replay1742
public import LeanPool.Collatz.Certificate.Sieve.Replay1743
public import LeanPool.Collatz.Certificate.Sieve.Replay1744
public import LeanPool.Collatz.Certificate.Sieve.Replay1745
public import LeanPool.Collatz.Certificate.Sieve.Replay1746
public import LeanPool.Collatz.Certificate.Sieve.Replay1747
public import LeanPool.Collatz.Certificate.Sieve.Replay1748
public import LeanPool.Collatz.Certificate.Sieve.Replay1749
public import LeanPool.Collatz.Certificate.Sieve.Replay1750
public import LeanPool.Collatz.Certificate.Sieve.Replay1751
public import LeanPool.Collatz.Certificate.Sieve.Replay1752
public import LeanPool.Collatz.Certificate.Sieve.Replay1753
public import LeanPool.Collatz.Certificate.Sieve.Replay1754
public import LeanPool.Collatz.Certificate.Sieve.Replay1755
public import LeanPool.Collatz.Certificate.Sieve.Replay1756
public import LeanPool.Collatz.Certificate.Sieve.Replay1757
public import LeanPool.Collatz.Certificate.Sieve.Replay1758
public import LeanPool.Collatz.Certificate.Sieve.Replay1759
public import LeanPool.Collatz.Certificate.Sieve.Replay1760
public import LeanPool.Collatz.Certificate.Sieve.Replay1761
public import LeanPool.Collatz.Certificate.Sieve.Replay1762
public import LeanPool.Collatz.Certificate.Sieve.Replay1763
public import LeanPool.Collatz.Certificate.Sieve.Replay1764
public import LeanPool.Collatz.Certificate.Sieve.Replay1765
public import LeanPool.Collatz.Certificate.Sieve.Replay1766
public import LeanPool.Collatz.Certificate.Sieve.Replay1767
public import LeanPool.Collatz.Certificate.Sieve.Replay1768
public import LeanPool.Collatz.Certificate.Sieve.Replay1769
public import LeanPool.Collatz.Certificate.Sieve.Replay1770
public import LeanPool.Collatz.Certificate.Sieve.Replay1771
public import LeanPool.Collatz.Certificate.Sieve.Replay1772
public import LeanPool.Collatz.Certificate.Sieve.Replay1773
public import LeanPool.Collatz.Certificate.Sieve.Replay1774
public import LeanPool.Collatz.Certificate.Sieve.Replay1775
public import LeanPool.Collatz.Certificate.Sieve.Replay1776
public import LeanPool.Collatz.Certificate.Sieve.Replay1777
public import LeanPool.Collatz.Certificate.Sieve.Replay1778
public import LeanPool.Collatz.Certificate.Sieve.Replay1779
public import LeanPool.Collatz.Certificate.Sieve.Replay1780
public import LeanPool.Collatz.Certificate.Sieve.Replay1781
public import LeanPool.Collatz.Certificate.Sieve.Replay1782
public import LeanPool.Collatz.Certificate.Sieve.Replay1783
public import LeanPool.Collatz.Certificate.Sieve.Replay1784
public import LeanPool.Collatz.Certificate.Sieve.Replay1785
public import LeanPool.Collatz.Certificate.Sieve.Replay1786
public import LeanPool.Collatz.Certificate.Sieve.Replay1787
public import LeanPool.Collatz.Certificate.Sieve.Replay1788
public import LeanPool.Collatz.Certificate.Sieve.Replay1789
public import LeanPool.Collatz.Certificate.Sieve.Replay1790
public import LeanPool.Collatz.Certificate.Sieve.Replay1791
public import LeanPool.Collatz.Certificate.Sieve.Replay1792
public import LeanPool.Collatz.Certificate.Sieve.Replay1793
public import LeanPool.Collatz.Certificate.Sieve.Replay1794
public import LeanPool.Collatz.Certificate.Sieve.Replay1795
public import LeanPool.Collatz.Certificate.Sieve.Replay1796
public import LeanPool.Collatz.Certificate.Sieve.Replay1797
public import LeanPool.Collatz.Certificate.Sieve.Replay1798
public import LeanPool.Collatz.Certificate.Sieve.Replay1799
public import LeanPool.Collatz.Certificate.Sieve.Replay1800
public import LeanPool.Collatz.Certificate.Sieve.Replay1801
public import LeanPool.Collatz.Certificate.Sieve.Replay1802
public import LeanPool.Collatz.Certificate.Sieve.Replay1803
public import LeanPool.Collatz.Certificate.Sieve.Replay1804
public import LeanPool.Collatz.Certificate.Sieve.Replay1805
public import LeanPool.Collatz.Certificate.Sieve.Replay1806
public import LeanPool.Collatz.Certificate.Sieve.Replay1807
public import LeanPool.Collatz.Certificate.Sieve.Replay1808
public import LeanPool.Collatz.Certificate.Sieve.Replay1809
public import LeanPool.Collatz.Certificate.Sieve.Replay1810
public import LeanPool.Collatz.Certificate.Sieve.Replay1811
public import LeanPool.Collatz.Certificate.Sieve.Replay1812
public import LeanPool.Collatz.Certificate.Sieve.Replay1813
public import LeanPool.Collatz.Certificate.Sieve.Replay1814
public import LeanPool.Collatz.Certificate.Sieve.Replay1815
public import LeanPool.Collatz.Certificate.Sieve.Replay1816
public import LeanPool.Collatz.Certificate.Sieve.Replay1817

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_743 :
    boundedSieve 434 1000 8 16 743 = true :=
  boundedSieve_of_children class_17_743 class_17_66279

private theorem class_15_743 :
    boundedSieve 434 1000 9 15 743 = true :=
  boundedSieve_of_children class_16_743 class_16_33511

private theorem class_14_743 :
    boundedSieve 434 1000 10 14 743 = true :=
  boundedSieve_of_children class_15_743 class_15_17127

private theorem class_16_8935 :
    boundedSieve 434 1000 8 16 8935 = true :=
  boundedSieve_of_children class_17_8935 class_17_74471

private theorem class_16_41703 :
    boundedSieve 434 1000 8 16 41703 = true :=
  boundedSieve_of_children class_17_41703 class_17_107239

private theorem class_15_8935 :
    boundedSieve 434 1000 9 15 8935 = true :=
  boundedSieve_of_children class_16_8935 class_16_41703

private theorem class_16_25319 :
    boundedSieve 434 1000 8 16 25319 = true :=
  boundedSieve_of_children class_17_25319 class_17_90855

private theorem class_15_25319 :
    boundedSieve 434 1000 9 15 25319 = true :=
  boundedSieve_of_children class_16_25319 class_16_58087

private theorem class_14_8935 :
    boundedSieve 434 1000 10 14 8935 = true :=
  boundedSieve_of_children class_15_8935 class_15_25319

private theorem class_13_743 :
    boundedSieve 434 1000 11 13 743 = true :=
  boundedSieve_of_children class_14_743 class_14_8935

private theorem class_16_29415 :
    boundedSieve 434 1000 8 16 29415 = true :=
  boundedSieve_of_children class_17_29415 class_17_94951

private theorem class_15_29415 :
    boundedSieve 434 1000 9 15 29415 = true :=
  boundedSieve_of_children class_16_29415 class_16_62183

private theorem class_14_13031 :
    boundedSieve 434 1000 10 14 13031 = true :=
  boundedSieve_of_children class_15_13031 class_15_29415

private theorem class_13_4839 :
    boundedSieve 434 1000 11 13 4839 = true :=
  boundedSieve_of_children class_14_4839 class_14_13031

private theorem class_12_743 :
    boundedSieve 434 1000 12 12 743 = true :=
  boundedSieve_of_children class_13_743 class_13_4839

private theorem class_16_51943 :
    boundedSieve 434 1000 8 16 51943 = true :=
  boundedSieve_of_children class_17_51943 class_17_117479

private theorem class_15_19175 :
    boundedSieve 434 1000 9 15 19175 = true :=
  boundedSieve_of_children class_16_19175 class_16_51943

private theorem class_14_2791 :
    boundedSieve 434 1000 10 14 2791 = true :=
  boundedSieve_of_children class_15_2791 class_15_19175

private theorem class_16_10983 :
    boundedSieve 434 1000 8 16 10983 = true :=
  boundedSieve_of_children class_17_10983 class_17_76519

private theorem class_15_10983 :
    boundedSieve 434 1000 9 15 10983 = true :=
  boundedSieve_of_children class_16_10983 class_16_43751

private theorem class_16_27367 :
    boundedSieve 434 1000 8 16 27367 = true :=
  boundedSieve_of_children class_17_27367 class_17_92903

private theorem class_16_60135 :
    boundedSieve 434 1000 8 16 60135 = true :=
  boundedSieve_of_children class_17_60135 class_17_125671

private theorem class_15_27367 :
    boundedSieve 434 1000 9 15 27367 = true :=
  boundedSieve_of_children class_16_27367 class_16_60135

private theorem class_14_10983 :
    boundedSieve 434 1000 10 14 10983 = true :=
  boundedSieve_of_children class_15_10983 class_15_27367

private theorem class_13_2791 :
    boundedSieve 434 1000 11 13 2791 = true :=
  boundedSieve_of_children class_14_2791 class_14_10983

private theorem class_16_6887 :
    boundedSieve 434 1000 8 16 6887 = true :=
  boundedSieve_of_children class_17_6887 class_17_72423

private theorem class_16_39655 :
    boundedSieve 434 1000 8 16 39655 = true :=
  boundedSieve_of_children class_17_39655 class_17_105191

private theorem class_15_6887 :
    boundedSieve 434 1000 9 15 6887 = true :=
  boundedSieve_of_children class_16_6887 class_16_39655

private theorem class_16_23271 :
    boundedSieve 434 1000 8 16 23271 = true :=
  boundedSieve_of_children class_17_23271 class_17_88807

private theorem class_15_23271 :
    boundedSieve 434 1000 9 15 23271 = true :=
  boundedSieve_of_children class_16_23271 class_16_56039

private theorem class_14_6887 :
    boundedSieve 434 1000 10 14 6887 = true :=
  boundedSieve_of_children class_15_6887 class_15_23271

private theorem class_16_15079 :
    boundedSieve 434 1000 8 16 15079 = true :=
  boundedSieve_of_children class_17_15079 class_17_80615

private theorem class_16_47847 :
    boundedSieve 434 1000 8 16 47847 = true :=
  boundedSieve_of_children class_17_47847 class_17_113383

private theorem class_15_15079 :
    boundedSieve 434 1000 9 15 15079 = true :=
  boundedSieve_of_children class_16_15079 class_16_47847

private theorem class_16_31463 :
    boundedSieve 434 1000 8 16 31463 = true :=
  boundedSieve_of_children class_17_31463 class_17_96999

private theorem class_16_64231 :
    boundedSieve 434 1000 8 16 64231 = true :=
  boundedSieve_of_children class_17_64231 class_17_129767

private theorem class_15_31463 :
    boundedSieve 434 1000 9 15 31463 = true :=
  boundedSieve_of_children class_16_31463 class_16_64231

private theorem class_14_15079 :
    boundedSieve 434 1000 10 14 15079 = true :=
  boundedSieve_of_children class_15_15079 class_15_31463

private theorem class_13_6887 :
    boundedSieve 434 1000 11 13 6887 = true :=
  boundedSieve_of_children class_14_6887 class_14_15079

private theorem class_12_2791 :
    boundedSieve 434 1000 12 12 2791 = true :=
  boundedSieve_of_children class_13_2791 class_13_6887

private theorem class_11_743 :
    boundedSieve 434 1000 13 11 743 = true :=
  boundedSieve_of_children class_12_743 class_12_2791

private theorem class_16_18151 :
    boundedSieve 434 1000 8 16 18151 = true :=
  boundedSieve_of_children class_17_18151 class_17_83687

private theorem class_15_18151 :
    boundedSieve 434 1000 9 15 18151 = true :=
  boundedSieve_of_children class_16_18151 class_16_50919

private theorem class_14_1767 :
    boundedSieve 434 1000 10 14 1767 = true :=
  boundedSieve_of_children class_15_1767 class_15_18151

private theorem class_13_1767 :
    boundedSieve 434 1000 11 13 1767 = true :=
  boundedSieve_of_children class_14_1767 class_14_9959

private theorem class_16_55015 :
    boundedSieve 434 1000 8 16 55015 = true :=
  boundedSieve_of_children class_17_55015 class_17_120551

private theorem class_15_22247 :
    boundedSieve 434 1000 9 15 22247 = true :=
  boundedSieve_of_children class_16_22247 class_16_55015

private theorem class_14_5863 :
    boundedSieve 434 1000 10 14 5863 = true :=
  boundedSieve_of_children class_15_5863 class_15_22247

private theorem class_16_14055 :
    boundedSieve 434 1000 8 16 14055 = true :=
  boundedSieve_of_children class_17_14055 class_17_79591

private theorem class_15_14055 :
    boundedSieve 434 1000 9 15 14055 = true :=
  boundedSieve_of_children class_16_14055 class_16_46823

private theorem class_16_30439 :
    boundedSieve 434 1000 8 16 30439 = true :=
  boundedSieve_of_children class_17_30439 class_17_95975

private theorem class_16_63207 :
    boundedSieve 434 1000 8 16 63207 = true :=
  boundedSieve_of_children class_17_63207 class_17_128743

private theorem class_15_30439 :
    boundedSieve 434 1000 9 15 30439 = true :=
  boundedSieve_of_children class_16_30439 class_16_63207

private theorem class_14_14055 :
    boundedSieve 434 1000 10 14 14055 = true :=
  boundedSieve_of_children class_15_14055 class_15_30439

private theorem class_13_5863 :
    boundedSieve 434 1000 11 13 5863 = true :=
  boundedSieve_of_children class_14_5863 class_14_14055

private theorem class_12_1767 :
    boundedSieve 434 1000 12 12 1767 = true :=
  boundedSieve_of_children class_13_1767 class_13_5863

private theorem class_16_61159 :
    boundedSieve 434 1000 8 16 61159 = true :=
  boundedSieve_of_children class_17_61159 class_17_126695

private theorem class_15_28391 :
    boundedSieve 434 1000 9 15 28391 = true :=
  boundedSieve_of_children class_16_28391 class_16_61159

private theorem class_14_12007 :
    boundedSieve 434 1000 10 14 12007 = true :=
  boundedSieve_of_children class_15_12007 class_15_28391

private theorem class_13_3815 :
    boundedSieve 434 1000 11 13 3815 = true :=
  boundedSieve_of_children class_14_3815 class_14_12007

private theorem class_12_3815 :
    boundedSieve 434 1000 12 12 3815 = true :=
  boundedSieve_of_children class_13_3815 class_13_7911

private theorem class_11_1767 :
    boundedSieve 434 1000 13 11 1767 = true :=
  boundedSieve_of_children class_12_1767 class_12_3815

private theorem class_10_743 :
    boundedSieve 434 1000 14 10 743 = true :=
  boundedSieve_of_children class_11_743 class_11_1767

private theorem class_16_751 :
    boundedSieve 434 1000 8 16 751 = true :=
  boundedSieve_of_children class_17_751 class_17_66287

private theorem class_15_751 :
    boundedSieve 434 1000 9 15 751 = true :=
  boundedSieve_of_children class_16_751 class_16_33519

private theorem class_14_751 :
    boundedSieve 434 1000 10 14 751 = true :=
  boundedSieve_of_children class_15_751 class_15_17135

private theorem class_16_8943 :
    boundedSieve 434 1000 8 16 8943 = true :=
  boundedSieve_of_children class_17_8943 class_17_74479

private theorem class_16_41711 :
    boundedSieve 434 1000 8 16 41711 = true :=
  boundedSieve_of_children class_17_41711 class_17_107247

private theorem class_15_8943 :
    boundedSieve 434 1000 9 15 8943 = true :=
  boundedSieve_of_children class_16_8943 class_16_41711

private theorem class_16_25327 :
    boundedSieve 434 1000 8 16 25327 = true :=
  boundedSieve_of_children class_17_25327 class_17_90863

private theorem class_15_25327 :
    boundedSieve 434 1000 9 15 25327 = true :=
  boundedSieve_of_children class_16_25327 class_16_58095

private theorem class_14_8943 :
    boundedSieve 434 1000 10 14 8943 = true :=
  boundedSieve_of_children class_15_8943 class_15_25327

private theorem class_13_751 :
    boundedSieve 434 1000 11 13 751 = true :=
  boundedSieve_of_children class_14_751 class_14_8943

private theorem class_16_37615 :
    boundedSieve 434 1000 8 16 37615 = true :=
  boundedSieve_of_children class_17_37615 class_17_103151

private theorem class_15_4847 :
    boundedSieve 434 1000 9 15 4847 = true :=
  boundedSieve_of_children class_16_4847 class_16_37615

private theorem class_16_21231 :
    boundedSieve 434 1000 8 16 21231 = true :=
  boundedSieve_of_children class_17_21231 class_17_86767

private theorem class_16_53999 :
    boundedSieve 434 1000 8 16 53999 = true :=
  boundedSieve_of_children class_17_53999 class_17_119535

private theorem class_15_21231 :
    boundedSieve 434 1000 9 15 21231 = true :=
  boundedSieve_of_children class_16_21231 class_16_53999

private theorem class_14_4847 :
    boundedSieve 434 1000 10 14 4847 = true :=
  boundedSieve_of_children class_15_4847 class_15_21231

private theorem class_16_13039 :
    boundedSieve 434 1000 8 16 13039 = true :=
  boundedSieve_of_children class_17_13039 class_17_78575

private theorem class_16_45807 :
    boundedSieve 434 1000 8 16 45807 = true :=
  boundedSieve_of_children class_17_45807 class_17_111343

private theorem class_15_13039 :
    boundedSieve 434 1000 9 15 13039 = true :=
  boundedSieve_of_children class_16_13039 class_16_45807

private theorem class_16_29423 :
    boundedSieve 434 1000 8 16 29423 = true :=
  boundedSieve_of_children class_17_29423 class_17_94959

private theorem class_16_62191 :
    boundedSieve 434 1000 8 16 62191 = true :=
  boundedSieve_of_children class_17_62191 class_17_127727

private theorem class_15_29423 :
    boundedSieve 434 1000 9 15 29423 = true :=
  boundedSieve_of_children class_16_29423 class_16_62191

private theorem class_14_13039 :
    boundedSieve 434 1000 10 14 13039 = true :=
  boundedSieve_of_children class_15_13039 class_15_29423

private theorem class_13_4847 :
    boundedSieve 434 1000 11 13 4847 = true :=
  boundedSieve_of_children class_14_4847 class_14_13039

private theorem class_12_751 :
    boundedSieve 434 1000 12 12 751 = true :=
  boundedSieve_of_children class_13_751 class_13_4847

private theorem class_16_43759 :
    boundedSieve 434 1000 8 16 43759 = true :=
  boundedSieve_of_children class_17_43759 class_17_109295

private theorem class_15_10991 :
    boundedSieve 434 1000 9 15 10991 = true :=
  boundedSieve_of_children class_16_10991 class_16_43759

private theorem class_14_10991 :
    boundedSieve 434 1000 10 14 10991 = true :=
  boundedSieve_of_children class_15_10991 class_15_27375

private theorem class_13_2799 :
    boundedSieve 434 1000 11 13 2799 = true :=
  boundedSieve_of_children class_14_2799 class_14_10991

private theorem class_16_39663 :
    boundedSieve 434 1000 8 16 39663 = true :=
  boundedSieve_of_children class_17_39663 class_17_105199

private theorem class_15_6895 :
    boundedSieve 434 1000 9 15 6895 = true :=
  boundedSieve_of_children class_16_6895 class_16_39663

private theorem class_16_23279 :
    boundedSieve 434 1000 8 16 23279 = true :=
  boundedSieve_of_children class_17_23279 class_17_88815

private theorem class_16_56047 :
    boundedSieve 434 1000 8 16 56047 = true :=
  boundedSieve_of_children class_17_56047 class_17_121583

private theorem class_15_23279 :
    boundedSieve 434 1000 9 15 23279 = true :=
  boundedSieve_of_children class_16_23279 class_16_56047

private theorem class_14_6895 :
    boundedSieve 434 1000 10 14 6895 = true :=
  boundedSieve_of_children class_15_6895 class_15_23279

private theorem class_16_15087 :
    boundedSieve 434 1000 8 16 15087 = true :=
  boundedSieve_of_children class_17_15087 class_17_80623

private theorem class_15_15087 :
    boundedSieve 434 1000 9 15 15087 = true :=
  boundedSieve_of_children class_16_15087 class_16_47855

private theorem class_14_15087 :
    boundedSieve 434 1000 10 14 15087 = true :=
  boundedSieve_of_children class_15_15087 class_15_31471

private theorem class_13_6895 :
    boundedSieve 434 1000 11 13 6895 = true :=
  boundedSieve_of_children class_14_6895 class_14_15087

private theorem class_12_2799 :
    boundedSieve 434 1000 12 12 2799 = true :=
  boundedSieve_of_children class_13_2799 class_13_6895

private theorem class_11_751 :
    boundedSieve 434 1000 13 11 751 = true :=
  boundedSieve_of_children class_12_751 class_12_2799

private theorem class_16_9967 :
    boundedSieve 434 1000 8 16 9967 = true :=
  boundedSieve_of_children class_17_9967 class_17_75503

private theorem class_15_9967 :
    boundedSieve 434 1000 9 15 9967 = true :=
  boundedSieve_of_children class_16_9967 class_16_42735

private theorem class_14_9967 :
    boundedSieve 434 1000 10 14 9967 = true :=
  boundedSieve_of_children class_15_9967 class_15_26351

private theorem class_13_1775 :
    boundedSieve 434 1000 11 13 1775 = true :=
  boundedSieve_of_children class_14_1775 class_14_9967

private theorem class_12_1775 :
    boundedSieve 434 1000 12 12 1775 = true :=
  boundedSieve_of_children class_13_1775 class_13_5871

private theorem class_16_3823 :
    boundedSieve 434 1000 8 16 3823 = true :=
  boundedSieve_of_children class_17_3823 class_17_69359

private theorem class_15_3823 :
    boundedSieve 434 1000 9 15 3823 = true :=
  boundedSieve_of_children class_16_3823 class_16_36591

private theorem class_14_3823 :
    boundedSieve 434 1000 10 14 3823 = true :=
  boundedSieve_of_children class_15_3823 class_15_20207

private theorem class_16_12015 :
    boundedSieve 434 1000 8 16 12015 = true :=
  boundedSieve_of_children class_17_12015 class_17_77551

private theorem class_16_44783 :
    boundedSieve 434 1000 8 16 44783 = true :=
  boundedSieve_of_children class_17_44783 class_17_110319

private theorem class_15_12015 :
    boundedSieve 434 1000 9 15 12015 = true :=
  boundedSieve_of_children class_16_12015 class_16_44783

private theorem class_16_28399 :
    boundedSieve 434 1000 8 16 28399 = true :=
  boundedSieve_of_children class_17_28399 class_17_93935

private theorem class_15_28399 :
    boundedSieve 434 1000 9 15 28399 = true :=
  boundedSieve_of_children class_16_28399 class_16_61167

private theorem class_14_12015 :
    boundedSieve 434 1000 10 14 12015 = true :=
  boundedSieve_of_children class_15_12015 class_15_28399

private theorem class_13_3823 :
    boundedSieve 434 1000 11 13 3823 = true :=
  boundedSieve_of_children class_14_3823 class_14_12015

private theorem class_16_32495 :
    boundedSieve 434 1000 8 16 32495 = true :=
  boundedSieve_of_children class_17_32495 class_17_98031

private theorem class_15_32495 :
    boundedSieve 434 1000 9 15 32495 = true :=
  boundedSieve_of_children class_16_32495 class_16_65263

private theorem class_14_16111 :
    boundedSieve 434 1000 10 14 16111 = true :=
  boundedSieve_of_children class_15_16111 class_15_32495

private theorem class_13_7919 :
    boundedSieve 434 1000 11 13 7919 = true :=
  boundedSieve_of_children class_14_7919 class_14_16111

private theorem class_12_3823 :
    boundedSieve 434 1000 12 12 3823 = true :=
  boundedSieve_of_children class_13_3823 class_13_7919

private theorem class_11_1775 :
    boundedSieve 434 1000 13 11 1775 = true :=
  boundedSieve_of_children class_12_1775 class_12_3823

private theorem class_10_751 :
    boundedSieve 434 1000 14 10 751 = true :=
  boundedSieve_of_children class_11_751 class_11_1775

private theorem singleton_736 : kallFrom (boundedSieve 434 1000 14 10) 736 1 = true :=
  kallFrom_single class_10_736

private theorem singleton_737 : kallFrom (boundedSieve 434 1000 14 10) 737 1 = true :=
  kallFrom_single class_10_737

private theorem range_736_738 : kallFrom (boundedSieve 434 1000 14 10) 736 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_736 singleton_737

private theorem singleton_738 : kallFrom (boundedSieve 434 1000 14 10) 738 1 = true :=
  kallFrom_single class_10_738

private theorem singleton_739 : kallFrom (boundedSieve 434 1000 14 10) 739 1 = true :=
  kallFrom_single class_10_739

private theorem range_738_740 : kallFrom (boundedSieve 434 1000 14 10) 738 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_738 singleton_739

private theorem range_736_740 : kallFrom (boundedSieve 434 1000 14 10) 736 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_736_738 range_738_740

private theorem singleton_740 : kallFrom (boundedSieve 434 1000 14 10) 740 1 = true :=
  kallFrom_single class_10_740

private theorem singleton_741 : kallFrom (boundedSieve 434 1000 14 10) 741 1 = true :=
  kallFrom_single class_10_741

private theorem range_740_742 : kallFrom (boundedSieve 434 1000 14 10) 740 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_740 singleton_741

private theorem singleton_742 : kallFrom (boundedSieve 434 1000 14 10) 742 1 = true :=
  kallFrom_single class_10_742

private theorem singleton_743 : kallFrom (boundedSieve 434 1000 14 10) 743 1 = true :=
  kallFrom_single class_10_743

private theorem range_742_744 : kallFrom (boundedSieve 434 1000 14 10) 742 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_742 singleton_743

private theorem range_740_744 : kallFrom (boundedSieve 434 1000 14 10) 740 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_740_742 range_742_744

private theorem range_736_744 : kallFrom (boundedSieve 434 1000 14 10) 736 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_736_740 range_740_744

private theorem singleton_744 : kallFrom (boundedSieve 434 1000 14 10) 744 1 = true :=
  kallFrom_single class_10_744

private theorem singleton_745 : kallFrom (boundedSieve 434 1000 14 10) 745 1 = true :=
  kallFrom_single class_10_745

private theorem range_744_746 : kallFrom (boundedSieve 434 1000 14 10) 744 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_744 singleton_745

private theorem singleton_746 : kallFrom (boundedSieve 434 1000 14 10) 746 1 = true :=
  kallFrom_single class_10_746

private theorem singleton_747 : kallFrom (boundedSieve 434 1000 14 10) 747 1 = true :=
  kallFrom_single class_10_747

private theorem range_746_748 : kallFrom (boundedSieve 434 1000 14 10) 746 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_746 singleton_747

private theorem range_744_748 : kallFrom (boundedSieve 434 1000 14 10) 744 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_744_746 range_746_748

private theorem singleton_748 : kallFrom (boundedSieve 434 1000 14 10) 748 1 = true :=
  kallFrom_single class_10_748

private theorem singleton_749 : kallFrom (boundedSieve 434 1000 14 10) 749 1 = true :=
  kallFrom_single class_10_749

private theorem range_748_750 : kallFrom (boundedSieve 434 1000 14 10) 748 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_748 singleton_749

private theorem singleton_750 : kallFrom (boundedSieve 434 1000 14 10) 750 1 = true :=
  kallFrom_single class_10_750

private theorem singleton_751 : kallFrom (boundedSieve 434 1000 14 10) 751 1 = true :=
  kallFrom_single class_10_751

private theorem range_750_752 : kallFrom (boundedSieve 434 1000 14 10) 750 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_750 singleton_751

private theorem range_748_752 : kallFrom (boundedSieve 434 1000 14 10) 748 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_748_750 range_750_752

private theorem range_744_752 : kallFrom (boundedSieve 434 1000 14 10) 744 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_744_748 range_748_752

private theorem range_736_752 : kallFrom (boundedSieve 434 1000 14 10) 736 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_736_744 range_744_752

theorem block_736_752 : kallFrom (boundedSieve 434 1000 14 10) 736 16 = true := range_736_752

end Collatz.Certificate
