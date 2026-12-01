/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2317
public import LeanPool.Collatz.Certificate.Sieve.Replay2318
public import LeanPool.Collatz.Certificate.Sieve.Replay2319
public import LeanPool.Collatz.Certificate.Sieve.Replay2320
public import LeanPool.Collatz.Certificate.Sieve.Replay2321
public import LeanPool.Collatz.Certificate.Sieve.Replay2322
public import LeanPool.Collatz.Certificate.Sieve.Replay2323
public import LeanPool.Collatz.Certificate.Sieve.Replay2324
public import LeanPool.Collatz.Certificate.Sieve.Replay2325
public import LeanPool.Collatz.Certificate.Sieve.Replay2326
public import LeanPool.Collatz.Certificate.Sieve.Replay2327
public import LeanPool.Collatz.Certificate.Sieve.Replay2328
public import LeanPool.Collatz.Certificate.Sieve.Replay2329
public import LeanPool.Collatz.Certificate.Sieve.Replay2330
public import LeanPool.Collatz.Certificate.Sieve.Replay2331
public import LeanPool.Collatz.Certificate.Sieve.Replay2332
public import LeanPool.Collatz.Certificate.Sieve.Replay2333
public import LeanPool.Collatz.Certificate.Sieve.Replay2334
public import LeanPool.Collatz.Certificate.Sieve.Replay2335

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_1007 :
    boundedSieve 434 1000 8 16 1007 = true :=
  boundedSieve_of_children class_17_1007 class_17_66543

private theorem class_15_1007 :
    boundedSieve 434 1000 9 15 1007 = true :=
  boundedSieve_of_children class_16_1007 class_16_33775

private theorem class_14_1007 :
    boundedSieve 434 1000 10 14 1007 = true :=
  boundedSieve_of_children class_15_1007 class_15_17391

private theorem class_13_1007 :
    boundedSieve 434 1000 11 13 1007 = true :=
  boundedSieve_of_children class_14_1007 class_14_9199

private theorem class_12_1007 :
    boundedSieve 434 1000 12 12 1007 = true :=
  boundedSieve_of_children class_13_1007 class_13_5103

private theorem class_16_3055 :
    boundedSieve 434 1000 8 16 3055 = true :=
  boundedSieve_of_children class_17_3055 class_17_68591

private theorem class_16_35823 :
    boundedSieve 434 1000 8 16 35823 = true :=
  boundedSieve_of_children class_17_35823 class_17_101359

private theorem class_15_3055 :
    boundedSieve 434 1000 9 15 3055 = true :=
  boundedSieve_of_children class_16_3055 class_16_35823

private theorem class_16_19439 :
    boundedSieve 434 1000 8 16 19439 = true :=
  boundedSieve_of_children class_17_19439 class_17_84975

private theorem class_15_19439 :
    boundedSieve 434 1000 9 15 19439 = true :=
  boundedSieve_of_children class_16_19439 class_16_52207

private theorem class_14_3055 :
    boundedSieve 434 1000 10 14 3055 = true :=
  boundedSieve_of_children class_15_3055 class_15_19439

private theorem class_16_60399 :
    boundedSieve 434 1000 8 16 60399 = true :=
  boundedSieve_of_children class_17_60399 class_17_125935

private theorem class_15_27631 :
    boundedSieve 434 1000 9 15 27631 = true :=
  boundedSieve_of_children class_16_27631 class_16_60399

private theorem class_14_11247 :
    boundedSieve 434 1000 10 14 11247 = true :=
  boundedSieve_of_children class_15_11247 class_15_27631

private theorem class_13_3055 :
    boundedSieve 434 1000 11 13 3055 = true :=
  boundedSieve_of_children class_14_3055 class_14_11247

private theorem class_16_23535 :
    boundedSieve 434 1000 8 16 23535 = true :=
  boundedSieve_of_children class_17_23535 class_17_89071

private theorem class_15_23535 :
    boundedSieve 434 1000 9 15 23535 = true :=
  boundedSieve_of_children class_16_23535 class_16_56303

private theorem class_14_7151 :
    boundedSieve 434 1000 10 14 7151 = true :=
  boundedSieve_of_children class_15_7151 class_15_23535

private theorem class_13_7151 :
    boundedSieve 434 1000 11 13 7151 = true :=
  boundedSieve_of_children class_14_7151 class_14_15343

private theorem class_12_3055 :
    boundedSieve 434 1000 12 12 3055 = true :=
  boundedSieve_of_children class_13_3055 class_13_7151

private theorem class_11_1007 :
    boundedSieve 434 1000 13 11 1007 = true :=
  boundedSieve_of_children class_12_1007 class_12_3055

private theorem class_16_32751 :
    boundedSieve 434 1000 8 16 32751 = true :=
  boundedSieve_of_children class_17_32751 class_17_98287

private theorem class_15_32751 :
    boundedSieve 434 1000 9 15 32751 = true :=
  boundedSieve_of_children class_16_32751 class_16_65519

private theorem class_14_16367 :
    boundedSieve 434 1000 10 14 16367 = true :=
  boundedSieve_of_children class_15_16367 class_15_32751

private theorem class_13_8175 :
    boundedSieve 434 1000 11 13 8175 = true :=
  boundedSieve_of_children class_14_8175 class_14_16367

private theorem class_12_4079 :
    boundedSieve 434 1000 12 12 4079 = true :=
  boundedSieve_of_children class_13_4079 class_13_8175

private theorem class_11_2031 :
    boundedSieve 434 1000 13 11 2031 = true :=
  boundedSieve_of_children class_12_2031 class_12_4079

private theorem class_10_1007 :
    boundedSieve 434 1000 14 10 1007 = true :=
  boundedSieve_of_children class_11_1007 class_11_2031

private theorem singleton_992 : kallFrom (boundedSieve 434 1000 14 10) 992 1 = true :=
  kallFrom_single class_10_992

private theorem singleton_993 : kallFrom (boundedSieve 434 1000 14 10) 993 1 = true :=
  kallFrom_single class_10_993

private theorem range_992_994 : kallFrom (boundedSieve 434 1000 14 10) 992 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_992 singleton_993

private theorem singleton_994 : kallFrom (boundedSieve 434 1000 14 10) 994 1 = true :=
  kallFrom_single class_10_994

private theorem singleton_995 : kallFrom (boundedSieve 434 1000 14 10) 995 1 = true :=
  kallFrom_single class_10_995

private theorem range_994_996 : kallFrom (boundedSieve 434 1000 14 10) 994 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_994 singleton_995

private theorem range_992_996 : kallFrom (boundedSieve 434 1000 14 10) 992 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_992_994 range_994_996

private theorem singleton_996 : kallFrom (boundedSieve 434 1000 14 10) 996 1 = true :=
  kallFrom_single class_10_996

private theorem singleton_997 : kallFrom (boundedSieve 434 1000 14 10) 997 1 = true :=
  kallFrom_single class_10_997

private theorem range_996_998 : kallFrom (boundedSieve 434 1000 14 10) 996 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_996 singleton_997

private theorem singleton_998 : kallFrom (boundedSieve 434 1000 14 10) 998 1 = true :=
  kallFrom_single class_10_998

private theorem singleton_999 : kallFrom (boundedSieve 434 1000 14 10) 999 1 = true :=
  kallFrom_single class_10_999

private theorem range_998_1000 : kallFrom (boundedSieve 434 1000 14 10) 998 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_998 singleton_999

private theorem range_996_1000 : kallFrom (boundedSieve 434 1000 14 10) 996 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_996_998 range_998_1000

private theorem range_992_1000 : kallFrom (boundedSieve 434 1000 14 10) 992 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_992_996 range_996_1000

private theorem singleton_1000 : kallFrom (boundedSieve 434 1000 14 10) 1000 1 = true :=
  kallFrom_single class_10_1000

private theorem singleton_1001 : kallFrom (boundedSieve 434 1000 14 10) 1001 1 = true :=
  kallFrom_single class_10_1001

private theorem range_1000_1002 : kallFrom (boundedSieve 434 1000 14 10) 1000 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_1000 singleton_1001

private theorem singleton_1002 : kallFrom (boundedSieve 434 1000 14 10) 1002 1 = true :=
  kallFrom_single class_10_1002

private theorem singleton_1003 : kallFrom (boundedSieve 434 1000 14 10) 1003 1 = true :=
  kallFrom_single class_10_1003

private theorem range_1002_1004 : kallFrom (boundedSieve 434 1000 14 10) 1002 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_1002 singleton_1003

private theorem range_1000_1004 : kallFrom (boundedSieve 434 1000 14 10) 1000 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_1000_1002 range_1002_1004

private theorem singleton_1004 : kallFrom (boundedSieve 434 1000 14 10) 1004 1 = true :=
  kallFrom_single class_10_1004

private theorem singleton_1005 : kallFrom (boundedSieve 434 1000 14 10) 1005 1 = true :=
  kallFrom_single class_10_1005

private theorem range_1004_1006 : kallFrom (boundedSieve 434 1000 14 10) 1004 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_1004 singleton_1005

private theorem singleton_1006 : kallFrom (boundedSieve 434 1000 14 10) 1006 1 = true :=
  kallFrom_single class_10_1006

private theorem singleton_1007 : kallFrom (boundedSieve 434 1000 14 10) 1007 1 = true :=
  kallFrom_single class_10_1007

private theorem range_1006_1008 : kallFrom (boundedSieve 434 1000 14 10) 1006 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_1006 singleton_1007

private theorem range_1004_1008 : kallFrom (boundedSieve 434 1000 14 10) 1004 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_1004_1006 range_1006_1008

private theorem range_1000_1008 : kallFrom (boundedSieve 434 1000 14 10) 1000 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_1000_1004 range_1004_1008

private theorem range_992_1008 : kallFrom (boundedSieve 434 1000 14 10) 992 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_992_1000 range_1000_1008

theorem block_992_1008 : kallFrom (boundedSieve 434 1000 14 10) 992 16 = true := range_992_1008

end Collatz.Certificate
