/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0128
public import LeanPool.Collatz.Certificate.Sieve.Replay0129
public import LeanPool.Collatz.Certificate.Sieve.Replay0130
public import LeanPool.Collatz.Certificate.Sieve.Replay0131
public import LeanPool.Collatz.Certificate.Sieve.Replay0132
public import LeanPool.Collatz.Certificate.Sieve.Replay0133
public import LeanPool.Collatz.Certificate.Sieve.Replay0134
public import LeanPool.Collatz.Certificate.Sieve.Replay0135
public import LeanPool.Collatz.Certificate.Sieve.Replay0136
public import LeanPool.Collatz.Certificate.Sieve.Replay0137
public import LeanPool.Collatz.Certificate.Sieve.Replay0138
public import LeanPool.Collatz.Certificate.Sieve.Replay0139
public import LeanPool.Collatz.Certificate.Sieve.Replay0140
public import LeanPool.Collatz.Certificate.Sieve.Replay0141
public import LeanPool.Collatz.Certificate.Sieve.Replay0142
public import LeanPool.Collatz.Certificate.Sieve.Replay0143
public import LeanPool.Collatz.Certificate.Sieve.Replay0144
public import LeanPool.Collatz.Certificate.Sieve.Replay0145
public import LeanPool.Collatz.Certificate.Sieve.Replay0146
public import LeanPool.Collatz.Certificate.Sieve.Replay0147

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_71 :
    boundedSieve 434 1000 8 16 71 = true :=
  boundedSieve_of_children class_17_71 class_17_65607

private theorem class_15_71 :
    boundedSieve 434 1000 9 15 71 = true :=
  boundedSieve_of_children class_16_71 class_16_32839

private theorem class_14_71 :
    boundedSieve 434 1000 10 14 71 = true :=
  boundedSieve_of_children class_15_71 class_15_16455

private theorem class_13_71 :
    boundedSieve 434 1000 11 13 71 = true :=
  boundedSieve_of_children class_14_71 class_14_8263

private theorem class_16_36935 :
    boundedSieve 434 1000 8 16 36935 = true :=
  boundedSieve_of_children class_17_36935 class_17_102471

private theorem class_15_4167 :
    boundedSieve 434 1000 9 15 4167 = true :=
  boundedSieve_of_children class_16_4167 class_16_36935

private theorem class_14_4167 :
    boundedSieve 434 1000 10 14 4167 = true :=
  boundedSieve_of_children class_15_4167 class_15_20551

private theorem class_16_12359 :
    boundedSieve 434 1000 8 16 12359 = true :=
  boundedSieve_of_children class_17_12359 class_17_77895

private theorem class_16_45127 :
    boundedSieve 434 1000 8 16 45127 = true :=
  boundedSieve_of_children class_17_45127 class_17_110663

private theorem class_15_12359 :
    boundedSieve 434 1000 9 15 12359 = true :=
  boundedSieve_of_children class_16_12359 class_16_45127

private theorem class_16_61511 :
    boundedSieve 434 1000 8 16 61511 = true :=
  boundedSieve_of_children class_17_61511 class_17_127047

private theorem class_15_28743 :
    boundedSieve 434 1000 9 15 28743 = true :=
  boundedSieve_of_children class_16_28743 class_16_61511

private theorem class_14_12359 :
    boundedSieve 434 1000 10 14 12359 = true :=
  boundedSieve_of_children class_15_12359 class_15_28743

private theorem class_13_4167 :
    boundedSieve 434 1000 11 13 4167 = true :=
  boundedSieve_of_children class_14_4167 class_14_12359

private theorem class_12_71 :
    boundedSieve 434 1000 12 12 71 = true :=
  boundedSieve_of_children class_13_71 class_13_4167

private theorem class_16_43079 :
    boundedSieve 434 1000 8 16 43079 = true :=
  boundedSieve_of_children class_17_43079 class_17_108615

private theorem class_15_10311 :
    boundedSieve 434 1000 9 15 10311 = true :=
  boundedSieve_of_children class_16_10311 class_16_43079

private theorem class_14_10311 :
    boundedSieve 434 1000 10 14 10311 = true :=
  boundedSieve_of_children class_15_10311 class_15_26695

private theorem class_13_2119 :
    boundedSieve 434 1000 11 13 2119 = true :=
  boundedSieve_of_children class_14_2119 class_14_10311

private theorem class_12_2119 :
    boundedSieve 434 1000 12 12 2119 = true :=
  boundedSieve_of_children class_13_2119 class_13_6215

private theorem class_11_71 :
    boundedSieve 434 1000 13 11 71 = true :=
  boundedSieve_of_children class_12_71 class_12_2119

private theorem class_16_9287 :
    boundedSieve 434 1000 8 16 9287 = true :=
  boundedSieve_of_children class_17_9287 class_17_74823

private theorem class_15_9287 :
    boundedSieve 434 1000 9 15 9287 = true :=
  boundedSieve_of_children class_16_9287 class_16_42055

private theorem class_14_9287 :
    boundedSieve 434 1000 10 14 9287 = true :=
  boundedSieve_of_children class_15_9287 class_15_25671

private theorem class_13_1095 :
    boundedSieve 434 1000 11 13 1095 = true :=
  boundedSieve_of_children class_14_1095 class_14_9287

private theorem class_12_1095 :
    boundedSieve 434 1000 12 12 1095 = true :=
  boundedSieve_of_children class_13_1095 class_13_5191

private theorem class_11_1095 :
    boundedSieve 434 1000 13 11 1095 = true :=
  boundedSieve_of_children class_12_1095 class_12_3143

private theorem class_10_71 :
    boundedSieve 434 1000 14 10 71 = true :=
  boundedSieve_of_children class_11_71 class_11_1095

private theorem singleton_64 : kallFrom (boundedSieve 434 1000 14 10) 64 1 = true :=
  kallFrom_single class_10_64

private theorem singleton_65 : kallFrom (boundedSieve 434 1000 14 10) 65 1 = true :=
  kallFrom_single class_10_65

private theorem range_64_66 : kallFrom (boundedSieve 434 1000 14 10) 64 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_64 singleton_65

private theorem singleton_66 : kallFrom (boundedSieve 434 1000 14 10) 66 1 = true :=
  kallFrom_single class_10_66

private theorem singleton_67 : kallFrom (boundedSieve 434 1000 14 10) 67 1 = true :=
  kallFrom_single class_10_67

private theorem range_66_68 : kallFrom (boundedSieve 434 1000 14 10) 66 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_66 singleton_67

private theorem range_64_68 : kallFrom (boundedSieve 434 1000 14 10) 64 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_64_66 range_66_68

private theorem singleton_68 : kallFrom (boundedSieve 434 1000 14 10) 68 1 = true :=
  kallFrom_single class_10_68

private theorem singleton_69 : kallFrom (boundedSieve 434 1000 14 10) 69 1 = true :=
  kallFrom_single class_10_69

private theorem range_68_70 : kallFrom (boundedSieve 434 1000 14 10) 68 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_68 singleton_69

private theorem singleton_70 : kallFrom (boundedSieve 434 1000 14 10) 70 1 = true :=
  kallFrom_single class_10_70

private theorem singleton_71 : kallFrom (boundedSieve 434 1000 14 10) 71 1 = true :=
  kallFrom_single class_10_71

private theorem range_70_72 : kallFrom (boundedSieve 434 1000 14 10) 70 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_70 singleton_71

private theorem range_68_72 : kallFrom (boundedSieve 434 1000 14 10) 68 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_68_70 range_70_72

private theorem range_64_72 : kallFrom (boundedSieve 434 1000 14 10) 64 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_64_68 range_68_72

private theorem singleton_72 : kallFrom (boundedSieve 434 1000 14 10) 72 1 = true :=
  kallFrom_single class_10_72

private theorem singleton_73 : kallFrom (boundedSieve 434 1000 14 10) 73 1 = true :=
  kallFrom_single class_10_73

private theorem range_72_74 : kallFrom (boundedSieve 434 1000 14 10) 72 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_72 singleton_73

private theorem singleton_74 : kallFrom (boundedSieve 434 1000 14 10) 74 1 = true :=
  kallFrom_single class_10_74

private theorem singleton_75 : kallFrom (boundedSieve 434 1000 14 10) 75 1 = true :=
  kallFrom_single class_10_75

private theorem range_74_76 : kallFrom (boundedSieve 434 1000 14 10) 74 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_74 singleton_75

private theorem range_72_76 : kallFrom (boundedSieve 434 1000 14 10) 72 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_72_74 range_74_76

private theorem singleton_76 : kallFrom (boundedSieve 434 1000 14 10) 76 1 = true :=
  kallFrom_single class_10_76

private theorem singleton_77 : kallFrom (boundedSieve 434 1000 14 10) 77 1 = true :=
  kallFrom_single class_10_77

private theorem range_76_78 : kallFrom (boundedSieve 434 1000 14 10) 76 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_76 singleton_77

private theorem singleton_78 : kallFrom (boundedSieve 434 1000 14 10) 78 1 = true :=
  kallFrom_single class_10_78

private theorem singleton_79 : kallFrom (boundedSieve 434 1000 14 10) 79 1 = true :=
  kallFrom_single class_10_79

private theorem range_78_80 : kallFrom (boundedSieve 434 1000 14 10) 78 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_78 singleton_79

private theorem range_76_80 : kallFrom (boundedSieve 434 1000 14 10) 76 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_76_78 range_78_80

private theorem range_72_80 : kallFrom (boundedSieve 434 1000 14 10) 72 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_72_76 range_76_80

private theorem range_64_80 : kallFrom (boundedSieve 434 1000 14 10) 64 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_64_72 range_72_80

theorem block_64_80 : kallFrom (boundedSieve 434 1000 14 10) 64 16 = true := range_64_80

end Collatz.Certificate
