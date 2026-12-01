/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2051
public import LeanPool.Collatz.Certificate.Sieve.Replay2052
public import LeanPool.Collatz.Certificate.Sieve.Replay2053
public import LeanPool.Collatz.Certificate.Sieve.Replay2054
public import LeanPool.Collatz.Certificate.Sieve.Replay2055
public import LeanPool.Collatz.Certificate.Sieve.Replay2056
public import LeanPool.Collatz.Certificate.Sieve.Replay2057
public import LeanPool.Collatz.Certificate.Sieve.Replay2058
public import LeanPool.Collatz.Certificate.Sieve.Replay2059
public import LeanPool.Collatz.Certificate.Sieve.Replay2060
public import LeanPool.Collatz.Certificate.Sieve.Replay2061
public import LeanPool.Collatz.Certificate.Sieve.Replay2062
public import LeanPool.Collatz.Certificate.Sieve.Replay2063
public import LeanPool.Collatz.Certificate.Sieve.Replay2064
public import LeanPool.Collatz.Certificate.Sieve.Replay2065
public import LeanPool.Collatz.Certificate.Sieve.Replay2066
public import LeanPool.Collatz.Certificate.Sieve.Replay2067
public import LeanPool.Collatz.Certificate.Sieve.Replay2068
public import LeanPool.Collatz.Certificate.Sieve.Replay2069

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_50011 :
    boundedSieve 434 1000 8 16 50011 = true :=
  boundedSieve_of_children class_17_50011 class_17_115547

private theorem class_15_17243 :
    boundedSieve 434 1000 9 15 17243 = true :=
  boundedSieve_of_children class_16_17243 class_16_50011

private theorem class_14_859 :
    boundedSieve 434 1000 10 14 859 = true :=
  boundedSieve_of_children class_15_859 class_15_17243

private theorem class_13_859 :
    boundedSieve 434 1000 11 13 859 = true :=
  boundedSieve_of_children class_14_859 class_14_9051

private theorem class_12_859 :
    boundedSieve 434 1000 12 12 859 = true :=
  boundedSieve_of_children class_13_859 class_13_4955

private theorem class_11_859 :
    boundedSieve 434 1000 13 11 859 = true :=
  boundedSieve_of_children class_12_859 class_12_2907

private theorem class_16_18267 :
    boundedSieve 434 1000 8 16 18267 = true :=
  boundedSieve_of_children class_17_18267 class_17_83803

private theorem class_15_18267 :
    boundedSieve 434 1000 9 15 18267 = true :=
  boundedSieve_of_children class_16_18267 class_16_51035

private theorem class_14_1883 :
    boundedSieve 434 1000 10 14 1883 = true :=
  boundedSieve_of_children class_15_1883 class_15_18267

private theorem class_13_1883 :
    boundedSieve 434 1000 11 13 1883 = true :=
  boundedSieve_of_children class_14_1883 class_14_10075

private theorem class_12_1883 :
    boundedSieve 434 1000 12 12 1883 = true :=
  boundedSieve_of_children class_13_1883 class_13_5979

private theorem class_16_36699 :
    boundedSieve 434 1000 8 16 36699 = true :=
  boundedSieve_of_children class_17_36699 class_17_102235

private theorem class_15_3931 :
    boundedSieve 434 1000 9 15 3931 = true :=
  boundedSieve_of_children class_16_3931 class_16_36699

private theorem class_16_20315 :
    boundedSieve 434 1000 8 16 20315 = true :=
  boundedSieve_of_children class_17_20315 class_17_85851

private theorem class_16_53083 :
    boundedSieve 434 1000 8 16 53083 = true :=
  boundedSieve_of_children class_17_53083 class_17_118619

private theorem class_15_20315 :
    boundedSieve 434 1000 9 15 20315 = true :=
  boundedSieve_of_children class_16_20315 class_16_53083

private theorem class_14_3931 :
    boundedSieve 434 1000 10 14 3931 = true :=
  boundedSieve_of_children class_15_3931 class_15_20315

private theorem class_16_12123 :
    boundedSieve 434 1000 8 16 12123 = true :=
  boundedSieve_of_children class_17_12123 class_17_77659

private theorem class_15_12123 :
    boundedSieve 434 1000 9 15 12123 = true :=
  boundedSieve_of_children class_16_12123 class_16_44891

private theorem class_14_12123 :
    boundedSieve 434 1000 10 14 12123 = true :=
  boundedSieve_of_children class_15_12123 class_15_28507

private theorem class_13_3931 :
    boundedSieve 434 1000 11 13 3931 = true :=
  boundedSieve_of_children class_14_3931 class_14_12123

private theorem class_16_40795 :
    boundedSieve 434 1000 8 16 40795 = true :=
  boundedSieve_of_children class_17_40795 class_17_106331

private theorem class_15_8027 :
    boundedSieve 434 1000 9 15 8027 = true :=
  boundedSieve_of_children class_16_8027 class_16_40795

private theorem class_14_8027 :
    boundedSieve 434 1000 10 14 8027 = true :=
  boundedSieve_of_children class_15_8027 class_15_24411

private theorem class_13_8027 :
    boundedSieve 434 1000 11 13 8027 = true :=
  boundedSieve_of_children class_14_8027 class_14_16219

private theorem class_12_3931 :
    boundedSieve 434 1000 12 12 3931 = true :=
  boundedSieve_of_children class_13_3931 class_13_8027

private theorem class_11_1883 :
    boundedSieve 434 1000 13 11 1883 = true :=
  boundedSieve_of_children class_12_1883 class_12_3931

private theorem class_10_859 :
    boundedSieve 434 1000 14 10 859 = true :=
  boundedSieve_of_children class_11_859 class_11_1883

private theorem singleton_848 : kallFrom (boundedSieve 434 1000 14 10) 848 1 = true :=
  kallFrom_single class_10_848

private theorem singleton_849 : kallFrom (boundedSieve 434 1000 14 10) 849 1 = true :=
  kallFrom_single class_10_849

private theorem range_848_850 : kallFrom (boundedSieve 434 1000 14 10) 848 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_848 singleton_849

private theorem singleton_850 : kallFrom (boundedSieve 434 1000 14 10) 850 1 = true :=
  kallFrom_single class_10_850

private theorem singleton_851 : kallFrom (boundedSieve 434 1000 14 10) 851 1 = true :=
  kallFrom_single class_10_851

private theorem range_850_852 : kallFrom (boundedSieve 434 1000 14 10) 850 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_850 singleton_851

private theorem range_848_852 : kallFrom (boundedSieve 434 1000 14 10) 848 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_848_850 range_850_852

private theorem singleton_852 : kallFrom (boundedSieve 434 1000 14 10) 852 1 = true :=
  kallFrom_single class_10_852

private theorem singleton_853 : kallFrom (boundedSieve 434 1000 14 10) 853 1 = true :=
  kallFrom_single class_10_853

private theorem range_852_854 : kallFrom (boundedSieve 434 1000 14 10) 852 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_852 singleton_853

private theorem singleton_854 : kallFrom (boundedSieve 434 1000 14 10) 854 1 = true :=
  kallFrom_single class_10_854

private theorem singleton_855 : kallFrom (boundedSieve 434 1000 14 10) 855 1 = true :=
  kallFrom_single class_10_855

private theorem range_854_856 : kallFrom (boundedSieve 434 1000 14 10) 854 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_854 singleton_855

private theorem range_852_856 : kallFrom (boundedSieve 434 1000 14 10) 852 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_852_854 range_854_856

private theorem range_848_856 : kallFrom (boundedSieve 434 1000 14 10) 848 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_848_852 range_852_856

private theorem singleton_856 : kallFrom (boundedSieve 434 1000 14 10) 856 1 = true :=
  kallFrom_single class_10_856

private theorem singleton_857 : kallFrom (boundedSieve 434 1000 14 10) 857 1 = true :=
  kallFrom_single class_10_857

private theorem range_856_858 : kallFrom (boundedSieve 434 1000 14 10) 856 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_856 singleton_857

private theorem singleton_858 : kallFrom (boundedSieve 434 1000 14 10) 858 1 = true :=
  kallFrom_single class_10_858

private theorem singleton_859 : kallFrom (boundedSieve 434 1000 14 10) 859 1 = true :=
  kallFrom_single class_10_859

private theorem range_858_860 : kallFrom (boundedSieve 434 1000 14 10) 858 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_858 singleton_859

private theorem range_856_860 : kallFrom (boundedSieve 434 1000 14 10) 856 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_856_858 range_858_860

private theorem singleton_860 : kallFrom (boundedSieve 434 1000 14 10) 860 1 = true :=
  kallFrom_single class_10_860

private theorem singleton_861 : kallFrom (boundedSieve 434 1000 14 10) 861 1 = true :=
  kallFrom_single class_10_861

private theorem range_860_862 : kallFrom (boundedSieve 434 1000 14 10) 860 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_860 singleton_861

private theorem singleton_862 : kallFrom (boundedSieve 434 1000 14 10) 862 1 = true :=
  kallFrom_single class_10_862

private theorem singleton_863 : kallFrom (boundedSieve 434 1000 14 10) 863 1 = true :=
  kallFrom_single class_10_863

private theorem range_862_864 : kallFrom (boundedSieve 434 1000 14 10) 862 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_862 singleton_863

private theorem range_860_864 : kallFrom (boundedSieve 434 1000 14 10) 860 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_860_862 range_862_864

private theorem range_856_864 : kallFrom (boundedSieve 434 1000 14 10) 856 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_856_860 range_860_864

private theorem range_848_864 : kallFrom (boundedSieve 434 1000 14 10) 848 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_848_856 range_856_864

theorem block_848_864 : kallFrom (boundedSieve 434 1000 14 10) 848 16 = true := range_848_864

end Collatz.Certificate
