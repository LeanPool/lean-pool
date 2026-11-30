/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2233
public import LeanPool.Collatz.Certificate.Sieve.Replay2234
public import LeanPool.Collatz.Certificate.Sieve.Replay2235
public import LeanPool.Collatz.Certificate.Sieve.Replay2236
public import LeanPool.Collatz.Certificate.Sieve.Replay2237
public import LeanPool.Collatz.Certificate.Sieve.Replay2238
public import LeanPool.Collatz.Certificate.Sieve.Replay2239
public import LeanPool.Collatz.Certificate.Sieve.Replay2240
public import LeanPool.Collatz.Certificate.Sieve.Replay2241
public import LeanPool.Collatz.Certificate.Sieve.Replay2242
public import LeanPool.Collatz.Certificate.Sieve.Replay2243
public import LeanPool.Collatz.Certificate.Sieve.Replay2244
public import LeanPool.Collatz.Certificate.Sieve.Replay2245
public import LeanPool.Collatz.Certificate.Sieve.Replay2246
public import LeanPool.Collatz.Certificate.Sieve.Replay2247
public import LeanPool.Collatz.Certificate.Sieve.Replay2248
public import LeanPool.Collatz.Certificate.Sieve.Replay2249
public import LeanPool.Collatz.Certificate.Sieve.Replay2250
public import LeanPool.Collatz.Certificate.Sieve.Replay2251
public import LeanPool.Collatz.Certificate.Sieve.Replay2252

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_11175 :
    boundedSieve 434 1000 8 16 11175 = true :=
  boundedSieve_of_children class_17_11175 class_17_76711

private theorem class_15_11175 :
    boundedSieve 434 1000 9 15 11175 = true :=
  boundedSieve_of_children class_16_11175 class_16_43943

private theorem class_14_11175 :
    boundedSieve 434 1000 10 14 11175 = true :=
  boundedSieve_of_children class_15_11175 class_15_27559

private theorem class_13_2983 :
    boundedSieve 434 1000 11 13 2983 = true :=
  boundedSieve_of_children class_14_2983 class_14_11175

private theorem class_12_2983 :
    boundedSieve 434 1000 12 12 2983 = true :=
  boundedSieve_of_children class_13_2983 class_13_7079

private theorem class_11_935 :
    boundedSieve 434 1000 13 11 935 = true :=
  boundedSieve_of_children class_12_935 class_12_2983

private theorem class_16_1959 :
    boundedSieve 434 1000 8 16 1959 = true :=
  boundedSieve_of_children class_17_1959 class_17_67495

private theorem class_15_1959 :
    boundedSieve 434 1000 9 15 1959 = true :=
  boundedSieve_of_children class_16_1959 class_16_34727

private theorem class_14_1959 :
    boundedSieve 434 1000 10 14 1959 = true :=
  boundedSieve_of_children class_15_1959 class_15_18343

private theorem class_13_1959 :
    boundedSieve 434 1000 11 13 1959 = true :=
  boundedSieve_of_children class_14_1959 class_14_10151

private theorem class_16_38823 :
    boundedSieve 434 1000 8 16 38823 = true :=
  boundedSieve_of_children class_17_38823 class_17_104359

private theorem class_15_6055 :
    boundedSieve 434 1000 9 15 6055 = true :=
  boundedSieve_of_children class_16_6055 class_16_38823

private theorem class_14_6055 :
    boundedSieve 434 1000 10 14 6055 = true :=
  boundedSieve_of_children class_15_6055 class_15_22439

private theorem class_16_14247 :
    boundedSieve 434 1000 8 16 14247 = true :=
  boundedSieve_of_children class_17_14247 class_17_79783

private theorem class_16_47015 :
    boundedSieve 434 1000 8 16 47015 = true :=
  boundedSieve_of_children class_17_47015 class_17_112551

private theorem class_15_14247 :
    boundedSieve 434 1000 9 15 14247 = true :=
  boundedSieve_of_children class_16_14247 class_16_47015

private theorem class_16_63399 :
    boundedSieve 434 1000 8 16 63399 = true :=
  boundedSieve_of_children class_17_63399 class_17_128935

private theorem class_15_30631 :
    boundedSieve 434 1000 9 15 30631 = true :=
  boundedSieve_of_children class_16_30631 class_16_63399

private theorem class_14_14247 :
    boundedSieve 434 1000 10 14 14247 = true :=
  boundedSieve_of_children class_15_14247 class_15_30631

private theorem class_13_6055 :
    boundedSieve 434 1000 11 13 6055 = true :=
  boundedSieve_of_children class_14_6055 class_14_14247

private theorem class_12_1959 :
    boundedSieve 434 1000 12 12 1959 = true :=
  boundedSieve_of_children class_13_1959 class_13_6055

private theorem class_16_44967 :
    boundedSieve 434 1000 8 16 44967 = true :=
  boundedSieve_of_children class_17_44967 class_17_110503

private theorem class_15_12199 :
    boundedSieve 434 1000 9 15 12199 = true :=
  boundedSieve_of_children class_16_12199 class_16_44967

private theorem class_14_12199 :
    boundedSieve 434 1000 10 14 12199 = true :=
  boundedSieve_of_children class_15_12199 class_15_28583

private theorem class_13_4007 :
    boundedSieve 434 1000 11 13 4007 = true :=
  boundedSieve_of_children class_14_4007 class_14_12199

private theorem class_12_4007 :
    boundedSieve 434 1000 12 12 4007 = true :=
  boundedSieve_of_children class_13_4007 class_13_8103

private theorem class_11_1959 :
    boundedSieve 434 1000 13 11 1959 = true :=
  boundedSieve_of_children class_12_1959 class_12_4007

private theorem class_10_935 :
    boundedSieve 434 1000 14 10 935 = true :=
  boundedSieve_of_children class_11_935 class_11_1959

private theorem singleton_928 : kallFrom (boundedSieve 434 1000 14 10) 928 1 = true :=
  kallFrom_single class_10_928

private theorem singleton_929 : kallFrom (boundedSieve 434 1000 14 10) 929 1 = true :=
  kallFrom_single class_10_929

private theorem range_928_930 : kallFrom (boundedSieve 434 1000 14 10) 928 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_928 singleton_929

private theorem singleton_930 : kallFrom (boundedSieve 434 1000 14 10) 930 1 = true :=
  kallFrom_single class_10_930

private theorem singleton_931 : kallFrom (boundedSieve 434 1000 14 10) 931 1 = true :=
  kallFrom_single class_10_931

private theorem range_930_932 : kallFrom (boundedSieve 434 1000 14 10) 930 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_930 singleton_931

private theorem range_928_932 : kallFrom (boundedSieve 434 1000 14 10) 928 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_928_930 range_930_932

private theorem singleton_932 : kallFrom (boundedSieve 434 1000 14 10) 932 1 = true :=
  kallFrom_single class_10_932

private theorem singleton_933 : kallFrom (boundedSieve 434 1000 14 10) 933 1 = true :=
  kallFrom_single class_10_933

private theorem range_932_934 : kallFrom (boundedSieve 434 1000 14 10) 932 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_932 singleton_933

private theorem singleton_934 : kallFrom (boundedSieve 434 1000 14 10) 934 1 = true :=
  kallFrom_single class_10_934

private theorem singleton_935 : kallFrom (boundedSieve 434 1000 14 10) 935 1 = true :=
  kallFrom_single class_10_935

private theorem range_934_936 : kallFrom (boundedSieve 434 1000 14 10) 934 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_934 singleton_935

private theorem range_932_936 : kallFrom (boundedSieve 434 1000 14 10) 932 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_932_934 range_934_936

private theorem range_928_936 : kallFrom (boundedSieve 434 1000 14 10) 928 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_928_932 range_932_936

private theorem singleton_936 : kallFrom (boundedSieve 434 1000 14 10) 936 1 = true :=
  kallFrom_single class_10_936

private theorem singleton_937 : kallFrom (boundedSieve 434 1000 14 10) 937 1 = true :=
  kallFrom_single class_10_937

private theorem range_936_938 : kallFrom (boundedSieve 434 1000 14 10) 936 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_936 singleton_937

private theorem singleton_938 : kallFrom (boundedSieve 434 1000 14 10) 938 1 = true :=
  kallFrom_single class_10_938

private theorem singleton_939 : kallFrom (boundedSieve 434 1000 14 10) 939 1 = true :=
  kallFrom_single class_10_939

private theorem range_938_940 : kallFrom (boundedSieve 434 1000 14 10) 938 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_938 singleton_939

private theorem range_936_940 : kallFrom (boundedSieve 434 1000 14 10) 936 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_936_938 range_938_940

private theorem singleton_940 : kallFrom (boundedSieve 434 1000 14 10) 940 1 = true :=
  kallFrom_single class_10_940

private theorem singleton_941 : kallFrom (boundedSieve 434 1000 14 10) 941 1 = true :=
  kallFrom_single class_10_941

private theorem range_940_942 : kallFrom (boundedSieve 434 1000 14 10) 940 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_940 singleton_941

private theorem singleton_942 : kallFrom (boundedSieve 434 1000 14 10) 942 1 = true :=
  kallFrom_single class_10_942

private theorem singleton_943 : kallFrom (boundedSieve 434 1000 14 10) 943 1 = true :=
  kallFrom_single class_10_943

private theorem range_942_944 : kallFrom (boundedSieve 434 1000 14 10) 942 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_942 singleton_943

private theorem range_940_944 : kallFrom (boundedSieve 434 1000 14 10) 940 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_940_942 range_942_944

private theorem range_936_944 : kallFrom (boundedSieve 434 1000 14 10) 936 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_936_940 range_940_944

private theorem range_928_944 : kallFrom (boundedSieve 434 1000 14 10) 928 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_928_936 range_936_944

theorem block_928_944 : kallFrom (boundedSieve 434 1000 14 10) 928 16 = true := range_928_944

end Collatz.Certificate
