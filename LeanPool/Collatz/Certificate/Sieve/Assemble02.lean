/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0093
public import LeanPool.Collatz.Certificate.Sieve.Replay0094
public import LeanPool.Collatz.Certificate.Sieve.Replay0095
public import LeanPool.Collatz.Certificate.Sieve.Replay0096
public import LeanPool.Collatz.Certificate.Sieve.Replay0097
public import LeanPool.Collatz.Certificate.Sieve.Replay0098
public import LeanPool.Collatz.Certificate.Sieve.Replay0099
public import LeanPool.Collatz.Certificate.Sieve.Replay0100
public import LeanPool.Collatz.Certificate.Sieve.Replay0101
public import LeanPool.Collatz.Certificate.Sieve.Replay0102
public import LeanPool.Collatz.Certificate.Sieve.Replay0103
public import LeanPool.Collatz.Certificate.Sieve.Replay0104
public import LeanPool.Collatz.Certificate.Sieve.Replay0105
public import LeanPool.Collatz.Certificate.Sieve.Replay0106
public import LeanPool.Collatz.Certificate.Sieve.Replay0107
public import LeanPool.Collatz.Certificate.Sieve.Replay0108
public import LeanPool.Collatz.Certificate.Sieve.Replay0109

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_47 :
    boundedSieve 434 1000 8 16 47 = true :=
  boundedSieve_of_children class_17_47 class_17_65583

private theorem class_15_47 :
    boundedSieve 434 1000 9 15 47 = true :=
  boundedSieve_of_children class_16_47 class_16_32815

private theorem class_14_47 :
    boundedSieve 434 1000 10 14 47 = true :=
  boundedSieve_of_children class_15_47 class_15_16431

private theorem class_16_8239 :
    boundedSieve 434 1000 8 16 8239 = true :=
  boundedSieve_of_children class_17_8239 class_17_73775

private theorem class_16_41007 :
    boundedSieve 434 1000 8 16 41007 = true :=
  boundedSieve_of_children class_17_41007 class_17_106543

private theorem class_15_8239 :
    boundedSieve 434 1000 9 15 8239 = true :=
  boundedSieve_of_children class_16_8239 class_16_41007

private theorem class_16_24623 :
    boundedSieve 434 1000 8 16 24623 = true :=
  boundedSieve_of_children class_17_24623 class_17_90159

private theorem class_15_24623 :
    boundedSieve 434 1000 9 15 24623 = true :=
  boundedSieve_of_children class_16_24623 class_16_57391

private theorem class_14_8239 :
    boundedSieve 434 1000 10 14 8239 = true :=
  boundedSieve_of_children class_15_8239 class_15_24623

private theorem class_13_47 :
    boundedSieve 434 1000 11 13 47 = true :=
  boundedSieve_of_children class_14_47 class_14_8239

private theorem class_16_28719 :
    boundedSieve 434 1000 8 16 28719 = true :=
  boundedSieve_of_children class_17_28719 class_17_94255

private theorem class_15_28719 :
    boundedSieve 434 1000 9 15 28719 = true :=
  boundedSieve_of_children class_16_28719 class_16_61487

private theorem class_14_12335 :
    boundedSieve 434 1000 10 14 12335 = true :=
  boundedSieve_of_children class_15_12335 class_15_28719

private theorem class_13_4143 :
    boundedSieve 434 1000 11 13 4143 = true :=
  boundedSieve_of_children class_14_4143 class_14_12335

private theorem class_12_47 :
    boundedSieve 434 1000 12 12 47 = true :=
  boundedSieve_of_children class_13_47 class_13_4143

private theorem class_16_6191 :
    boundedSieve 434 1000 8 16 6191 = true :=
  boundedSieve_of_children class_17_6191 class_17_71727

private theorem class_15_6191 :
    boundedSieve 434 1000 9 15 6191 = true :=
  boundedSieve_of_children class_16_6191 class_16_38959

private theorem class_14_6191 :
    boundedSieve 434 1000 10 14 6191 = true :=
  boundedSieve_of_children class_15_6191 class_15_22575

private theorem class_13_6191 :
    boundedSieve 434 1000 11 13 6191 = true :=
  boundedSieve_of_children class_14_6191 class_14_14383

private theorem class_12_2095 :
    boundedSieve 434 1000 12 12 2095 = true :=
  boundedSieve_of_children class_13_2095 class_13_6191

private theorem class_11_47 :
    boundedSieve 434 1000 13 11 47 = true :=
  boundedSieve_of_children class_12_47 class_12_2095

private theorem class_16_37935 :
    boundedSieve 434 1000 8 16 37935 = true :=
  boundedSieve_of_children class_17_37935 class_17_103471

private theorem class_15_5167 :
    boundedSieve 434 1000 9 15 5167 = true :=
  boundedSieve_of_children class_16_5167 class_16_37935

private theorem class_14_5167 :
    boundedSieve 434 1000 10 14 5167 = true :=
  boundedSieve_of_children class_15_5167 class_15_21551

private theorem class_13_5167 :
    boundedSieve 434 1000 11 13 5167 = true :=
  boundedSieve_of_children class_14_5167 class_14_13359

private theorem class_12_1071 :
    boundedSieve 434 1000 12 12 1071 = true :=
  boundedSieve_of_children class_13_1071 class_13_5167

private theorem class_11_1071 :
    boundedSieve 434 1000 13 11 1071 = true :=
  boundedSieve_of_children class_12_1071 class_12_3119

private theorem class_10_47 :
    boundedSieve 434 1000 14 10 47 = true :=
  boundedSieve_of_children class_11_47 class_11_1071

private theorem singleton_32 : kallFrom (boundedSieve 434 1000 14 10) 32 1 = true :=
  kallFrom_single class_10_32

private theorem singleton_33 : kallFrom (boundedSieve 434 1000 14 10) 33 1 = true :=
  kallFrom_single class_10_33

private theorem range_32_34 : kallFrom (boundedSieve 434 1000 14 10) 32 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_32 singleton_33

private theorem singleton_34 : kallFrom (boundedSieve 434 1000 14 10) 34 1 = true :=
  kallFrom_single class_10_34

private theorem singleton_35 : kallFrom (boundedSieve 434 1000 14 10) 35 1 = true :=
  kallFrom_single class_10_35

private theorem range_34_36 : kallFrom (boundedSieve 434 1000 14 10) 34 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_34 singleton_35

private theorem range_32_36 : kallFrom (boundedSieve 434 1000 14 10) 32 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_32_34 range_34_36

private theorem singleton_36 : kallFrom (boundedSieve 434 1000 14 10) 36 1 = true :=
  kallFrom_single class_10_36

private theorem singleton_37 : kallFrom (boundedSieve 434 1000 14 10) 37 1 = true :=
  kallFrom_single class_10_37

private theorem range_36_38 : kallFrom (boundedSieve 434 1000 14 10) 36 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_36 singleton_37

private theorem singleton_38 : kallFrom (boundedSieve 434 1000 14 10) 38 1 = true :=
  kallFrom_single class_10_38

private theorem singleton_39 : kallFrom (boundedSieve 434 1000 14 10) 39 1 = true :=
  kallFrom_single class_10_39

private theorem range_38_40 : kallFrom (boundedSieve 434 1000 14 10) 38 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_38 singleton_39

private theorem range_36_40 : kallFrom (boundedSieve 434 1000 14 10) 36 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_36_38 range_38_40

private theorem range_32_40 : kallFrom (boundedSieve 434 1000 14 10) 32 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_32_36 range_36_40

private theorem singleton_40 : kallFrom (boundedSieve 434 1000 14 10) 40 1 = true :=
  kallFrom_single class_10_40

private theorem singleton_41 : kallFrom (boundedSieve 434 1000 14 10) 41 1 = true :=
  kallFrom_single class_10_41

private theorem range_40_42 : kallFrom (boundedSieve 434 1000 14 10) 40 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_40 singleton_41

private theorem singleton_42 : kallFrom (boundedSieve 434 1000 14 10) 42 1 = true :=
  kallFrom_single class_10_42

private theorem singleton_43 : kallFrom (boundedSieve 434 1000 14 10) 43 1 = true :=
  kallFrom_single class_10_43

private theorem range_42_44 : kallFrom (boundedSieve 434 1000 14 10) 42 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_42 singleton_43

private theorem range_40_44 : kallFrom (boundedSieve 434 1000 14 10) 40 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_40_42 range_42_44

private theorem singleton_44 : kallFrom (boundedSieve 434 1000 14 10) 44 1 = true :=
  kallFrom_single class_10_44

private theorem singleton_45 : kallFrom (boundedSieve 434 1000 14 10) 45 1 = true :=
  kallFrom_single class_10_45

private theorem range_44_46 : kallFrom (boundedSieve 434 1000 14 10) 44 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_44 singleton_45

private theorem singleton_46 : kallFrom (boundedSieve 434 1000 14 10) 46 1 = true :=
  kallFrom_single class_10_46

private theorem singleton_47 : kallFrom (boundedSieve 434 1000 14 10) 47 1 = true :=
  kallFrom_single class_10_47

private theorem range_46_48 : kallFrom (boundedSieve 434 1000 14 10) 46 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_46 singleton_47

private theorem range_44_48 : kallFrom (boundedSieve 434 1000 14 10) 44 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_44_46 range_46_48

private theorem range_40_48 : kallFrom (boundedSieve 434 1000 14 10) 40 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_40_44 range_44_48

private theorem range_32_48 : kallFrom (boundedSieve 434 1000 14 10) 32 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_32_40 range_40_48

theorem block_32_48 : kallFrom (boundedSieve 434 1000 14 10) 32 16 = true := range_32_48

end Collatz.Certificate
