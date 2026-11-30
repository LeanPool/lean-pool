/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0001

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_0 : kallFrom (boundedSieve 434 1000 14 10) 0 1 = true :=
  kallFrom_single class_10_0

private theorem singleton_1 : kallFrom (boundedSieve 434 1000 14 10) 1 1 = true :=
  kallFrom_single class_10_1

private theorem range_0_2 : kallFrom (boundedSieve 434 1000 14 10) 0 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_0 singleton_1

private theorem singleton_2 : kallFrom (boundedSieve 434 1000 14 10) 2 1 = true :=
  kallFrom_single class_10_2

private theorem singleton_3 : kallFrom (boundedSieve 434 1000 14 10) 3 1 = true :=
  kallFrom_single class_10_3

private theorem range_2_4 : kallFrom (boundedSieve 434 1000 14 10) 2 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_2 singleton_3

private theorem range_0_4 : kallFrom (boundedSieve 434 1000 14 10) 0 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_0_2 range_2_4

private theorem singleton_4 : kallFrom (boundedSieve 434 1000 14 10) 4 1 = true :=
  kallFrom_single class_10_4

private theorem singleton_5 : kallFrom (boundedSieve 434 1000 14 10) 5 1 = true :=
  kallFrom_single class_10_5

private theorem range_4_6 : kallFrom (boundedSieve 434 1000 14 10) 4 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_4 singleton_5

private theorem singleton_6 : kallFrom (boundedSieve 434 1000 14 10) 6 1 = true :=
  kallFrom_single class_10_6

private theorem singleton_7 : kallFrom (boundedSieve 434 1000 14 10) 7 1 = true :=
  kallFrom_single class_10_7

private theorem range_6_8 : kallFrom (boundedSieve 434 1000 14 10) 6 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_6 singleton_7

private theorem range_4_8 : kallFrom (boundedSieve 434 1000 14 10) 4 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_4_6 range_6_8

private theorem range_0_8 : kallFrom (boundedSieve 434 1000 14 10) 0 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_0_4 range_4_8

private theorem singleton_8 : kallFrom (boundedSieve 434 1000 14 10) 8 1 = true :=
  kallFrom_single class_10_8

private theorem singleton_9 : kallFrom (boundedSieve 434 1000 14 10) 9 1 = true :=
  kallFrom_single class_10_9

private theorem range_8_10 : kallFrom (boundedSieve 434 1000 14 10) 8 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_8 singleton_9

private theorem singleton_10 : kallFrom (boundedSieve 434 1000 14 10) 10 1 = true :=
  kallFrom_single class_10_10

private theorem singleton_11 : kallFrom (boundedSieve 434 1000 14 10) 11 1 = true :=
  kallFrom_single class_10_11

private theorem range_10_12 : kallFrom (boundedSieve 434 1000 14 10) 10 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_10 singleton_11

private theorem range_8_12 : kallFrom (boundedSieve 434 1000 14 10) 8 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_8_10 range_10_12

private theorem singleton_12 : kallFrom (boundedSieve 434 1000 14 10) 12 1 = true :=
  kallFrom_single class_10_12

private theorem singleton_13 : kallFrom (boundedSieve 434 1000 14 10) 13 1 = true :=
  kallFrom_single class_10_13

private theorem range_12_14 : kallFrom (boundedSieve 434 1000 14 10) 12 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_12 singleton_13

private theorem singleton_14 : kallFrom (boundedSieve 434 1000 14 10) 14 1 = true :=
  kallFrom_single class_10_14

private theorem singleton_15 : kallFrom (boundedSieve 434 1000 14 10) 15 1 = true :=
  kallFrom_single class_10_15

private theorem range_14_16 : kallFrom (boundedSieve 434 1000 14 10) 14 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_14 singleton_15

private theorem range_12_16 : kallFrom (boundedSieve 434 1000 14 10) 12 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_12_14 range_14_16

private theorem range_8_16 : kallFrom (boundedSieve 434 1000 14 10) 8 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_8_12 range_12_16

private theorem range_0_16 : kallFrom (boundedSieve 434 1000 14 10) 0 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_0_8 range_8_16

theorem block_0_16 : kallFrom (boundedSieve 434 1000 14 10) 0 16 = true := range_0_16

end Collatz.Certificate
