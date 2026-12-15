/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2215
public import LeanPool.Collatz.Certificate.Sieve.Replay2216
public import LeanPool.Collatz.Certificate.Sieve.Replay2217
public import LeanPool.Collatz.Certificate.Sieve.Replay2218
public import LeanPool.Collatz.Certificate.Sieve.Replay2219
public import LeanPool.Collatz.Certificate.Sieve.Replay2220
public import LeanPool.Collatz.Certificate.Sieve.Replay2221
public import LeanPool.Collatz.Certificate.Sieve.Replay2222
public import LeanPool.Collatz.Certificate.Sieve.Replay2223
public import LeanPool.Collatz.Certificate.Sieve.Replay2224
public import LeanPool.Collatz.Certificate.Sieve.Replay2225
public import LeanPool.Collatz.Certificate.Sieve.Replay2226
public import LeanPool.Collatz.Certificate.Sieve.Replay2227
public import LeanPool.Collatz.Certificate.Sieve.Replay2228
public import LeanPool.Collatz.Certificate.Sieve.Replay2229
public import LeanPool.Collatz.Certificate.Sieve.Replay2230
public import LeanPool.Collatz.Certificate.Sieve.Replay2231
public import LeanPool.Collatz.Certificate.Sieve.Replay2232
public import LeanPool.Collatz.Certificate.Sieve.Replay2233

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_927 :
    boundedSieve 434 1000 8 16 927 = true :=
  boundedSieve_of_children class_17_927 class_17_66463

private theorem class_15_927 :
    boundedSieve 434 1000 9 15 927 = true :=
  boundedSieve_of_children class_16_927 class_16_33695

private theorem class_14_927 :
    boundedSieve 434 1000 10 14 927 = true :=
  boundedSieve_of_children class_15_927 class_15_17311

private theorem class_13_927 :
    boundedSieve 434 1000 11 13 927 = true :=
  boundedSieve_of_children class_14_927 class_14_9119

private theorem class_12_927 :
    boundedSieve 434 1000 12 12 927 = true :=
  boundedSieve_of_children class_13_927 class_13_5023

private theorem class_11_927 :
    boundedSieve 434 1000 13 11 927 = true :=
  boundedSieve_of_children class_12_927 class_12_2975

private theorem class_16_34719 :
    boundedSieve 434 1000 8 16 34719 = true :=
  boundedSieve_of_children class_17_34719 class_17_100255

private theorem class_15_1951 :
    boundedSieve 434 1000 9 15 1951 = true :=
  boundedSieve_of_children class_16_1951 class_16_34719

private theorem class_14_1951 :
    boundedSieve 434 1000 10 14 1951 = true :=
  boundedSieve_of_children class_15_1951 class_15_18335

private theorem class_13_1951 :
    boundedSieve 434 1000 11 13 1951 = true :=
  boundedSieve_of_children class_14_1951 class_14_10143

private theorem class_12_1951 :
    boundedSieve 434 1000 12 12 1951 = true :=
  boundedSieve_of_children class_13_1951 class_13_6047

private theorem class_16_3999 :
    boundedSieve 434 1000 8 16 3999 = true :=
  boundedSieve_of_children class_17_3999 class_17_69535

private theorem class_16_36767 :
    boundedSieve 434 1000 8 16 36767 = true :=
  boundedSieve_of_children class_17_36767 class_17_102303

private theorem class_15_3999 :
    boundedSieve 434 1000 9 15 3999 = true :=
  boundedSieve_of_children class_16_3999 class_16_36767

private theorem class_16_53151 :
    boundedSieve 434 1000 8 16 53151 = true :=
  boundedSieve_of_children class_17_53151 class_17_118687

private theorem class_15_20383 :
    boundedSieve 434 1000 9 15 20383 = true :=
  boundedSieve_of_children class_16_20383 class_16_53151

private theorem class_14_3999 :
    boundedSieve 434 1000 10 14 3999 = true :=
  boundedSieve_of_children class_15_3999 class_15_20383

private theorem class_16_28575 :
    boundedSieve 434 1000 8 16 28575 = true :=
  boundedSieve_of_children class_17_28575 class_17_94111

private theorem class_15_28575 :
    boundedSieve 434 1000 9 15 28575 = true :=
  boundedSieve_of_children class_16_28575 class_16_61343

private theorem class_14_12191 :
    boundedSieve 434 1000 10 14 12191 = true :=
  boundedSieve_of_children class_15_12191 class_15_28575

private theorem class_13_3999 :
    boundedSieve 434 1000 11 13 3999 = true :=
  boundedSieve_of_children class_14_3999 class_14_12191

private theorem class_16_57247 :
    boundedSieve 434 1000 8 16 57247 = true :=
  boundedSieve_of_children class_17_57247 class_17_122783

private theorem class_15_24479 :
    boundedSieve 434 1000 9 15 24479 = true :=
  boundedSieve_of_children class_16_24479 class_16_57247

private theorem class_14_8095 :
    boundedSieve 434 1000 10 14 8095 = true :=
  boundedSieve_of_children class_15_8095 class_15_24479

private theorem class_13_8095 :
    boundedSieve 434 1000 11 13 8095 = true :=
  boundedSieve_of_children class_14_8095 class_14_16287

private theorem class_12_3999 :
    boundedSieve 434 1000 12 12 3999 = true :=
  boundedSieve_of_children class_13_3999 class_13_8095

private theorem class_11_1951 :
    boundedSieve 434 1000 13 11 1951 = true :=
  boundedSieve_of_children class_12_1951 class_12_3999

private theorem class_10_927 :
    boundedSieve 434 1000 14 10 927 = true :=
  boundedSieve_of_children class_11_927 class_11_1951

private theorem singleton_912 : kallFrom (boundedSieve 434 1000 14 10) 912 1 = true :=
  kallFrom_single class_10_912

private theorem singleton_913 : kallFrom (boundedSieve 434 1000 14 10) 913 1 = true :=
  kallFrom_single class_10_913

private theorem range_912_914 : kallFrom (boundedSieve 434 1000 14 10) 912 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_912 singleton_913

private theorem singleton_914 : kallFrom (boundedSieve 434 1000 14 10) 914 1 = true :=
  kallFrom_single class_10_914

private theorem singleton_915 : kallFrom (boundedSieve 434 1000 14 10) 915 1 = true :=
  kallFrom_single class_10_915

private theorem range_914_916 : kallFrom (boundedSieve 434 1000 14 10) 914 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_914 singleton_915

private theorem range_912_916 : kallFrom (boundedSieve 434 1000 14 10) 912 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_912_914 range_914_916

private theorem singleton_916 : kallFrom (boundedSieve 434 1000 14 10) 916 1 = true :=
  kallFrom_single class_10_916

private theorem singleton_917 : kallFrom (boundedSieve 434 1000 14 10) 917 1 = true :=
  kallFrom_single class_10_917

private theorem range_916_918 : kallFrom (boundedSieve 434 1000 14 10) 916 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_916 singleton_917

private theorem singleton_918 : kallFrom (boundedSieve 434 1000 14 10) 918 1 = true :=
  kallFrom_single class_10_918

private theorem singleton_919 : kallFrom (boundedSieve 434 1000 14 10) 919 1 = true :=
  kallFrom_single class_10_919

private theorem range_918_920 : kallFrom (boundedSieve 434 1000 14 10) 918 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_918 singleton_919

private theorem range_916_920 : kallFrom (boundedSieve 434 1000 14 10) 916 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_916_918 range_918_920

private theorem range_912_920 : kallFrom (boundedSieve 434 1000 14 10) 912 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_912_916 range_916_920

private theorem singleton_920 : kallFrom (boundedSieve 434 1000 14 10) 920 1 = true :=
  kallFrom_single class_10_920

private theorem singleton_921 : kallFrom (boundedSieve 434 1000 14 10) 921 1 = true :=
  kallFrom_single class_10_921

private theorem range_920_922 : kallFrom (boundedSieve 434 1000 14 10) 920 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_920 singleton_921

private theorem singleton_922 : kallFrom (boundedSieve 434 1000 14 10) 922 1 = true :=
  kallFrom_single class_10_922

private theorem singleton_923 : kallFrom (boundedSieve 434 1000 14 10) 923 1 = true :=
  kallFrom_single class_10_923

private theorem range_922_924 : kallFrom (boundedSieve 434 1000 14 10) 922 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_922 singleton_923

private theorem range_920_924 : kallFrom (boundedSieve 434 1000 14 10) 920 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_920_922 range_922_924

private theorem singleton_924 : kallFrom (boundedSieve 434 1000 14 10) 924 1 = true :=
  kallFrom_single class_10_924

private theorem singleton_925 : kallFrom (boundedSieve 434 1000 14 10) 925 1 = true :=
  kallFrom_single class_10_925

private theorem range_924_926 : kallFrom (boundedSieve 434 1000 14 10) 924 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_924 singleton_925

private theorem singleton_926 : kallFrom (boundedSieve 434 1000 14 10) 926 1 = true :=
  kallFrom_single class_10_926

private theorem singleton_927 : kallFrom (boundedSieve 434 1000 14 10) 927 1 = true :=
  kallFrom_single class_10_927

private theorem range_926_928 : kallFrom (boundedSieve 434 1000 14 10) 926 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_926 singleton_927

private theorem range_924_928 : kallFrom (boundedSieve 434 1000 14 10) 924 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_924_926 range_926_928

private theorem range_920_928 : kallFrom (boundedSieve 434 1000 14 10) 920 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_920_924 range_924_928

private theorem range_912_928 : kallFrom (boundedSieve 434 1000 14 10) 912 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_912_920 range_920_928

theorem block_912_928 : kallFrom (boundedSieve 434 1000 14 10) 912 16 = true := range_912_928

end Collatz.Certificate
