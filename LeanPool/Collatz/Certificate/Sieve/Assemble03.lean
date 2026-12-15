/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0109
public import LeanPool.Collatz.Certificate.Sieve.Replay0110
public import LeanPool.Collatz.Certificate.Sieve.Replay0111
public import LeanPool.Collatz.Certificate.Sieve.Replay0112
public import LeanPool.Collatz.Certificate.Sieve.Replay0113
public import LeanPool.Collatz.Certificate.Sieve.Replay0114
public import LeanPool.Collatz.Certificate.Sieve.Replay0115
public import LeanPool.Collatz.Certificate.Sieve.Replay0116
public import LeanPool.Collatz.Certificate.Sieve.Replay0117
public import LeanPool.Collatz.Certificate.Sieve.Replay0118
public import LeanPool.Collatz.Certificate.Sieve.Replay0119
public import LeanPool.Collatz.Certificate.Sieve.Replay0120
public import LeanPool.Collatz.Certificate.Sieve.Replay0121
public import LeanPool.Collatz.Certificate.Sieve.Replay0122
public import LeanPool.Collatz.Certificate.Sieve.Replay0123
public import LeanPool.Collatz.Certificate.Sieve.Replay0124
public import LeanPool.Collatz.Certificate.Sieve.Replay0125
public import LeanPool.Collatz.Certificate.Sieve.Replay0126
public import LeanPool.Collatz.Certificate.Sieve.Replay0127
public import LeanPool.Collatz.Certificate.Sieve.Replay0128

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_32831 :
    boundedSieve 434 1000 8 16 32831 = true :=
  boundedSieve_of_children class_17_32831 class_17_98367

private theorem class_15_63 :
    boundedSieve 434 1000 9 15 63 = true :=
  boundedSieve_of_children class_16_63 class_16_32831

private theorem class_14_63 :
    boundedSieve 434 1000 10 14 63 = true :=
  boundedSieve_of_children class_15_63 class_15_16447

private theorem class_13_63 :
    boundedSieve 434 1000 11 13 63 = true :=
  boundedSieve_of_children class_14_63 class_14_8255

private theorem class_12_63 :
    boundedSieve 434 1000 12 12 63 = true :=
  boundedSieve_of_children class_13_63 class_13_4159

private theorem class_16_2111 :
    boundedSieve 434 1000 8 16 2111 = true :=
  boundedSieve_of_children class_17_2111 class_17_67647

private theorem class_16_34879 :
    boundedSieve 434 1000 8 16 34879 = true :=
  boundedSieve_of_children class_17_34879 class_17_100415

private theorem class_15_2111 :
    boundedSieve 434 1000 9 15 2111 = true :=
  boundedSieve_of_children class_16_2111 class_16_34879

private theorem class_16_51263 :
    boundedSieve 434 1000 8 16 51263 = true :=
  boundedSieve_of_children class_17_51263 class_17_116799

private theorem class_15_18495 :
    boundedSieve 434 1000 9 15 18495 = true :=
  boundedSieve_of_children class_16_18495 class_16_51263

private theorem class_14_2111 :
    boundedSieve 434 1000 10 14 2111 = true :=
  boundedSieve_of_children class_15_2111 class_15_18495

private theorem class_16_26687 :
    boundedSieve 434 1000 8 16 26687 = true :=
  boundedSieve_of_children class_17_26687 class_17_92223

private theorem class_15_26687 :
    boundedSieve 434 1000 9 15 26687 = true :=
  boundedSieve_of_children class_16_26687 class_16_59455

private theorem class_14_10303 :
    boundedSieve 434 1000 10 14 10303 = true :=
  boundedSieve_of_children class_15_10303 class_15_26687

private theorem class_13_2111 :
    boundedSieve 434 1000 11 13 2111 = true :=
  boundedSieve_of_children class_14_2111 class_14_10303

private theorem class_16_55359 :
    boundedSieve 434 1000 8 16 55359 = true :=
  boundedSieve_of_children class_17_55359 class_17_120895

private theorem class_15_22591 :
    boundedSieve 434 1000 9 15 22591 = true :=
  boundedSieve_of_children class_16_22591 class_16_55359

private theorem class_14_6207 :
    boundedSieve 434 1000 10 14 6207 = true :=
  boundedSieve_of_children class_15_6207 class_15_22591

private theorem class_13_6207 :
    boundedSieve 434 1000 11 13 6207 = true :=
  boundedSieve_of_children class_14_6207 class_14_14399

private theorem class_12_2111 :
    boundedSieve 434 1000 12 12 2111 = true :=
  boundedSieve_of_children class_13_2111 class_13_6207

private theorem class_11_63 :
    boundedSieve 434 1000 13 11 63 = true :=
  boundedSieve_of_children class_12_63 class_12_2111

private theorem class_16_64575 :
    boundedSieve 434 1000 8 16 64575 = true :=
  boundedSieve_of_children class_17_64575 class_17_130111

private theorem class_15_31807 :
    boundedSieve 434 1000 9 15 31807 = true :=
  boundedSieve_of_children class_16_31807 class_16_64575

private theorem class_14_15423 :
    boundedSieve 434 1000 10 14 15423 = true :=
  boundedSieve_of_children class_15_15423 class_15_31807

private theorem class_13_7231 :
    boundedSieve 434 1000 11 13 7231 = true :=
  boundedSieve_of_children class_14_7231 class_14_15423

private theorem class_12_3135 :
    boundedSieve 434 1000 12 12 3135 = true :=
  boundedSieve_of_children class_13_3135 class_13_7231

private theorem class_11_1087 :
    boundedSieve 434 1000 13 11 1087 = true :=
  boundedSieve_of_children class_12_1087 class_12_3135

private theorem class_10_63 :
    boundedSieve 434 1000 14 10 63 = true :=
  boundedSieve_of_children class_11_63 class_11_1087

private theorem singleton_48 : kallFrom (boundedSieve 434 1000 14 10) 48 1 = true :=
  kallFrom_single class_10_48

private theorem singleton_49 : kallFrom (boundedSieve 434 1000 14 10) 49 1 = true :=
  kallFrom_single class_10_49

private theorem range_48_50 : kallFrom (boundedSieve 434 1000 14 10) 48 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_48 singleton_49

private theorem singleton_50 : kallFrom (boundedSieve 434 1000 14 10) 50 1 = true :=
  kallFrom_single class_10_50

private theorem singleton_51 : kallFrom (boundedSieve 434 1000 14 10) 51 1 = true :=
  kallFrom_single class_10_51

private theorem range_50_52 : kallFrom (boundedSieve 434 1000 14 10) 50 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_50 singleton_51

private theorem range_48_52 : kallFrom (boundedSieve 434 1000 14 10) 48 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_48_50 range_50_52

private theorem singleton_52 : kallFrom (boundedSieve 434 1000 14 10) 52 1 = true :=
  kallFrom_single class_10_52

private theorem singleton_53 : kallFrom (boundedSieve 434 1000 14 10) 53 1 = true :=
  kallFrom_single class_10_53

private theorem range_52_54 : kallFrom (boundedSieve 434 1000 14 10) 52 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_52 singleton_53

private theorem singleton_54 : kallFrom (boundedSieve 434 1000 14 10) 54 1 = true :=
  kallFrom_single class_10_54

private theorem singleton_55 : kallFrom (boundedSieve 434 1000 14 10) 55 1 = true :=
  kallFrom_single class_10_55

private theorem range_54_56 : kallFrom (boundedSieve 434 1000 14 10) 54 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_54 singleton_55

private theorem range_52_56 : kallFrom (boundedSieve 434 1000 14 10) 52 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_52_54 range_54_56

private theorem range_48_56 : kallFrom (boundedSieve 434 1000 14 10) 48 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_48_52 range_52_56

private theorem singleton_56 : kallFrom (boundedSieve 434 1000 14 10) 56 1 = true :=
  kallFrom_single class_10_56

private theorem singleton_57 : kallFrom (boundedSieve 434 1000 14 10) 57 1 = true :=
  kallFrom_single class_10_57

private theorem range_56_58 : kallFrom (boundedSieve 434 1000 14 10) 56 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_56 singleton_57

private theorem singleton_58 : kallFrom (boundedSieve 434 1000 14 10) 58 1 = true :=
  kallFrom_single class_10_58

private theorem singleton_59 : kallFrom (boundedSieve 434 1000 14 10) 59 1 = true :=
  kallFrom_single class_10_59

private theorem range_58_60 : kallFrom (boundedSieve 434 1000 14 10) 58 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_58 singleton_59

private theorem range_56_60 : kallFrom (boundedSieve 434 1000 14 10) 56 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_56_58 range_58_60

private theorem singleton_60 : kallFrom (boundedSieve 434 1000 14 10) 60 1 = true :=
  kallFrom_single class_10_60

private theorem singleton_61 : kallFrom (boundedSieve 434 1000 14 10) 61 1 = true :=
  kallFrom_single class_10_61

private theorem range_60_62 : kallFrom (boundedSieve 434 1000 14 10) 60 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_60 singleton_61

private theorem singleton_62 : kallFrom (boundedSieve 434 1000 14 10) 62 1 = true :=
  kallFrom_single class_10_62

private theorem singleton_63 : kallFrom (boundedSieve 434 1000 14 10) 63 1 = true :=
  kallFrom_single class_10_63

private theorem range_62_64 : kallFrom (boundedSieve 434 1000 14 10) 62 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_62 singleton_63

private theorem range_60_64 : kallFrom (boundedSieve 434 1000 14 10) 60 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_60_62 range_62_64

private theorem range_56_64 : kallFrom (boundedSieve 434 1000 14 10) 56 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_56_60 range_60_64

private theorem range_48_64 : kallFrom (boundedSieve 434 1000 14 10) 48 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_48_56 range_56_64

theorem block_48_64 : kallFrom (boundedSieve 434 1000 14 10) 48 16 = true := range_48_64

end Collatz.Certificate
