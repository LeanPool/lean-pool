/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2033
public import LeanPool.Collatz.Certificate.Sieve.Replay2034
public import LeanPool.Collatz.Certificate.Sieve.Replay2035
public import LeanPool.Collatz.Certificate.Sieve.Replay2036
public import LeanPool.Collatz.Certificate.Sieve.Replay2037
public import LeanPool.Collatz.Certificate.Sieve.Replay2038
public import LeanPool.Collatz.Certificate.Sieve.Replay2039
public import LeanPool.Collatz.Certificate.Sieve.Replay2040
public import LeanPool.Collatz.Certificate.Sieve.Replay2041
public import LeanPool.Collatz.Certificate.Sieve.Replay2042
public import LeanPool.Collatz.Certificate.Sieve.Replay2043
public import LeanPool.Collatz.Certificate.Sieve.Replay2044
public import LeanPool.Collatz.Certificate.Sieve.Replay2045
public import LeanPool.Collatz.Certificate.Sieve.Replay2046
public import LeanPool.Collatz.Certificate.Sieve.Replay2047
public import LeanPool.Collatz.Certificate.Sieve.Replay2048
public import LeanPool.Collatz.Certificate.Sieve.Replay2049
public import LeanPool.Collatz.Certificate.Sieve.Replay2050
public import LeanPool.Collatz.Certificate.Sieve.Replay2051

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_9031 :
    boundedSieve 434 1000 8 16 9031 = true :=
  boundedSieve_of_children class_17_9031 class_17_74567

private theorem class_15_9031 :
    boundedSieve 434 1000 9 15 9031 = true :=
  boundedSieve_of_children class_16_9031 class_16_41799

private theorem class_14_9031 :
    boundedSieve 434 1000 10 14 9031 = true :=
  boundedSieve_of_children class_15_9031 class_15_25415

private theorem class_13_839 :
    boundedSieve 434 1000 11 13 839 = true :=
  boundedSieve_of_children class_14_839 class_14_9031

private theorem class_16_4935 :
    boundedSieve 434 1000 8 16 4935 = true :=
  boundedSieve_of_children class_17_4935 class_17_70471

private theorem class_15_4935 :
    boundedSieve 434 1000 9 15 4935 = true :=
  boundedSieve_of_children class_16_4935 class_16_37703

private theorem class_16_21319 :
    boundedSieve 434 1000 8 16 21319 = true :=
  boundedSieve_of_children class_17_21319 class_17_86855

private theorem class_16_54087 :
    boundedSieve 434 1000 8 16 54087 = true :=
  boundedSieve_of_children class_17_54087 class_17_119623

private theorem class_15_21319 :
    boundedSieve 434 1000 9 15 21319 = true :=
  boundedSieve_of_children class_16_21319 class_16_54087

private theorem class_14_4935 :
    boundedSieve 434 1000 10 14 4935 = true :=
  boundedSieve_of_children class_15_4935 class_15_21319

private theorem class_16_45895 :
    boundedSieve 434 1000 8 16 45895 = true :=
  boundedSieve_of_children class_17_45895 class_17_111431

private theorem class_15_13127 :
    boundedSieve 434 1000 9 15 13127 = true :=
  boundedSieve_of_children class_16_13127 class_16_45895

private theorem class_14_13127 :
    boundedSieve 434 1000 10 14 13127 = true :=
  boundedSieve_of_children class_15_13127 class_15_29511

private theorem class_13_4935 :
    boundedSieve 434 1000 11 13 4935 = true :=
  boundedSieve_of_children class_14_4935 class_14_13127

private theorem class_12_839 :
    boundedSieve 434 1000 12 12 839 = true :=
  boundedSieve_of_children class_13_839 class_13_4935

private theorem class_16_52039 :
    boundedSieve 434 1000 8 16 52039 = true :=
  boundedSieve_of_children class_17_52039 class_17_117575

private theorem class_15_19271 :
    boundedSieve 434 1000 9 15 19271 = true :=
  boundedSieve_of_children class_16_19271 class_16_52039

private theorem class_14_2887 :
    boundedSieve 434 1000 10 14 2887 = true :=
  boundedSieve_of_children class_15_2887 class_15_19271

private theorem class_13_2887 :
    boundedSieve 434 1000 11 13 2887 = true :=
  boundedSieve_of_children class_14_2887 class_14_11079

private theorem class_12_2887 :
    boundedSieve 434 1000 12 12 2887 = true :=
  boundedSieve_of_children class_13_2887 class_13_6983

private theorem class_11_839 :
    boundedSieve 434 1000 13 11 839 = true :=
  boundedSieve_of_children class_12_839 class_12_2887

private theorem class_16_18247 :
    boundedSieve 434 1000 8 16 18247 = true :=
  boundedSieve_of_children class_17_18247 class_17_83783

private theorem class_15_18247 :
    boundedSieve 434 1000 9 15 18247 = true :=
  boundedSieve_of_children class_16_18247 class_16_51015

private theorem class_14_1863 :
    boundedSieve 434 1000 10 14 1863 = true :=
  boundedSieve_of_children class_15_1863 class_15_18247

private theorem class_13_1863 :
    boundedSieve 434 1000 11 13 1863 = true :=
  boundedSieve_of_children class_14_1863 class_14_10055

private theorem class_12_1863 :
    boundedSieve 434 1000 12 12 1863 = true :=
  boundedSieve_of_children class_13_1863 class_13_5959

private theorem class_11_1863 :
    boundedSieve 434 1000 13 11 1863 = true :=
  boundedSieve_of_children class_12_1863 class_12_3911

private theorem class_10_839 :
    boundedSieve 434 1000 14 10 839 = true :=
  boundedSieve_of_children class_11_839 class_11_1863

private theorem singleton_832 : kallFrom (boundedSieve 434 1000 14 10) 832 1 = true :=
  kallFrom_single class_10_832

private theorem singleton_833 : kallFrom (boundedSieve 434 1000 14 10) 833 1 = true :=
  kallFrom_single class_10_833

private theorem range_832_834 : kallFrom (boundedSieve 434 1000 14 10) 832 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_832 singleton_833

private theorem singleton_834 : kallFrom (boundedSieve 434 1000 14 10) 834 1 = true :=
  kallFrom_single class_10_834

private theorem singleton_835 : kallFrom (boundedSieve 434 1000 14 10) 835 1 = true :=
  kallFrom_single class_10_835

private theorem range_834_836 : kallFrom (boundedSieve 434 1000 14 10) 834 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_834 singleton_835

private theorem range_832_836 : kallFrom (boundedSieve 434 1000 14 10) 832 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_832_834 range_834_836

private theorem singleton_836 : kallFrom (boundedSieve 434 1000 14 10) 836 1 = true :=
  kallFrom_single class_10_836

private theorem singleton_837 : kallFrom (boundedSieve 434 1000 14 10) 837 1 = true :=
  kallFrom_single class_10_837

private theorem range_836_838 : kallFrom (boundedSieve 434 1000 14 10) 836 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_836 singleton_837

private theorem singleton_838 : kallFrom (boundedSieve 434 1000 14 10) 838 1 = true :=
  kallFrom_single class_10_838

private theorem singleton_839 : kallFrom (boundedSieve 434 1000 14 10) 839 1 = true :=
  kallFrom_single class_10_839

private theorem range_838_840 : kallFrom (boundedSieve 434 1000 14 10) 838 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_838 singleton_839

private theorem range_836_840 : kallFrom (boundedSieve 434 1000 14 10) 836 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_836_838 range_838_840

private theorem range_832_840 : kallFrom (boundedSieve 434 1000 14 10) 832 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_832_836 range_836_840

private theorem singleton_840 : kallFrom (boundedSieve 434 1000 14 10) 840 1 = true :=
  kallFrom_single class_10_840

private theorem singleton_841 : kallFrom (boundedSieve 434 1000 14 10) 841 1 = true :=
  kallFrom_single class_10_841

private theorem range_840_842 : kallFrom (boundedSieve 434 1000 14 10) 840 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_840 singleton_841

private theorem singleton_842 : kallFrom (boundedSieve 434 1000 14 10) 842 1 = true :=
  kallFrom_single class_10_842

private theorem singleton_843 : kallFrom (boundedSieve 434 1000 14 10) 843 1 = true :=
  kallFrom_single class_10_843

private theorem range_842_844 : kallFrom (boundedSieve 434 1000 14 10) 842 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_842 singleton_843

private theorem range_840_844 : kallFrom (boundedSieve 434 1000 14 10) 840 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_840_842 range_842_844

private theorem singleton_844 : kallFrom (boundedSieve 434 1000 14 10) 844 1 = true :=
  kallFrom_single class_10_844

private theorem singleton_845 : kallFrom (boundedSieve 434 1000 14 10) 845 1 = true :=
  kallFrom_single class_10_845

private theorem range_844_846 : kallFrom (boundedSieve 434 1000 14 10) 844 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_844 singleton_845

private theorem singleton_846 : kallFrom (boundedSieve 434 1000 14 10) 846 1 = true :=
  kallFrom_single class_10_846

private theorem singleton_847 : kallFrom (boundedSieve 434 1000 14 10) 847 1 = true :=
  kallFrom_single class_10_847

private theorem range_846_848 : kallFrom (boundedSieve 434 1000 14 10) 846 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_846 singleton_847

private theorem range_844_848 : kallFrom (boundedSieve 434 1000 14 10) 844 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_844_846 range_846_848

private theorem range_840_848 : kallFrom (boundedSieve 434 1000 14 10) 840 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_840_844 range_844_848

private theorem range_832_848 : kallFrom (boundedSieve 434 1000 14 10) 832 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_832_840 range_840_848

theorem block_832_848 : kallFrom (boundedSieve 434 1000 14 10) 832 16 = true := range_832_848

end Collatz.Certificate
