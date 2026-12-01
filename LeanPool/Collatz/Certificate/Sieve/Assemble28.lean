/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1092
public import LeanPool.Collatz.Certificate.Sieve.Replay1093
public import LeanPool.Collatz.Certificate.Sieve.Replay1094
public import LeanPool.Collatz.Certificate.Sieve.Replay1095
public import LeanPool.Collatz.Certificate.Sieve.Replay1096
public import LeanPool.Collatz.Certificate.Sieve.Replay1097
public import LeanPool.Collatz.Certificate.Sieve.Replay1098
public import LeanPool.Collatz.Certificate.Sieve.Replay1099
public import LeanPool.Collatz.Certificate.Sieve.Replay1100
public import LeanPool.Collatz.Certificate.Sieve.Replay1101
public import LeanPool.Collatz.Certificate.Sieve.Replay1102
public import LeanPool.Collatz.Certificate.Sieve.Replay1103
public import LeanPool.Collatz.Certificate.Sieve.Replay1104
public import LeanPool.Collatz.Certificate.Sieve.Replay1105
public import LeanPool.Collatz.Certificate.Sieve.Replay1106
public import LeanPool.Collatz.Certificate.Sieve.Replay1107
public import LeanPool.Collatz.Certificate.Sieve.Replay1108
public import LeanPool.Collatz.Certificate.Sieve.Replay1109
public import LeanPool.Collatz.Certificate.Sieve.Replay1110
public import LeanPool.Collatz.Certificate.Sieve.Replay1111
public import LeanPool.Collatz.Certificate.Sieve.Replay1112

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_27087 :
    boundedSieve 434 1000 8 16 27087 = true :=
  boundedSieve_of_children class_17_27087 class_17_92623

private theorem class_15_27087 :
    boundedSieve 434 1000 9 15 27087 = true :=
  boundedSieve_of_children class_16_27087 class_16_59855

private theorem class_14_10703 :
    boundedSieve 434 1000 10 14 10703 = true :=
  boundedSieve_of_children class_15_10703 class_15_27087

private theorem class_13_2511 :
    boundedSieve 434 1000 11 13 2511 = true :=
  boundedSieve_of_children class_14_2511 class_14_10703

private theorem class_12_2511 :
    boundedSieve 434 1000 12 12 2511 = true :=
  boundedSieve_of_children class_13_2511 class_13_6607

private theorem class_11_463 :
    boundedSieve 434 1000 13 11 463 = true :=
  boundedSieve_of_children class_12_463 class_12_2511

private theorem class_16_17871 :
    boundedSieve 434 1000 8 16 17871 = true :=
  boundedSieve_of_children class_17_17871 class_17_83407

private theorem class_15_17871 :
    boundedSieve 434 1000 9 15 17871 = true :=
  boundedSieve_of_children class_16_17871 class_16_50639

private theorem class_14_1487 :
    boundedSieve 434 1000 10 14 1487 = true :=
  boundedSieve_of_children class_15_1487 class_15_17871

private theorem class_13_1487 :
    boundedSieve 434 1000 11 13 1487 = true :=
  boundedSieve_of_children class_14_1487 class_14_9679

private theorem class_16_54735 :
    boundedSieve 434 1000 8 16 54735 = true :=
  boundedSieve_of_children class_17_54735 class_17_120271

private theorem class_15_21967 :
    boundedSieve 434 1000 9 15 21967 = true :=
  boundedSieve_of_children class_16_21967 class_16_54735

private theorem class_14_5583 :
    boundedSieve 434 1000 10 14 5583 = true :=
  boundedSieve_of_children class_15_5583 class_15_21967

private theorem class_16_13775 :
    boundedSieve 434 1000 8 16 13775 = true :=
  boundedSieve_of_children class_17_13775 class_17_79311

private theorem class_15_13775 :
    boundedSieve 434 1000 9 15 13775 = true :=
  boundedSieve_of_children class_16_13775 class_16_46543

private theorem class_16_30159 :
    boundedSieve 434 1000 8 16 30159 = true :=
  boundedSieve_of_children class_17_30159 class_17_95695

private theorem class_16_62927 :
    boundedSieve 434 1000 8 16 62927 = true :=
  boundedSieve_of_children class_17_62927 class_17_128463

private theorem class_15_30159 :
    boundedSieve 434 1000 9 15 30159 = true :=
  boundedSieve_of_children class_16_30159 class_16_62927

private theorem class_14_13775 :
    boundedSieve 434 1000 10 14 13775 = true :=
  boundedSieve_of_children class_15_13775 class_15_30159

private theorem class_13_5583 :
    boundedSieve 434 1000 11 13 5583 = true :=
  boundedSieve_of_children class_14_5583 class_14_13775

private theorem class_12_1487 :
    boundedSieve 434 1000 12 12 1487 = true :=
  boundedSieve_of_children class_13_1487 class_13_5583

private theorem class_16_60879 :
    boundedSieve 434 1000 8 16 60879 = true :=
  boundedSieve_of_children class_17_60879 class_17_126415

private theorem class_15_28111 :
    boundedSieve 434 1000 9 15 28111 = true :=
  boundedSieve_of_children class_16_28111 class_16_60879

private theorem class_14_11727 :
    boundedSieve 434 1000 10 14 11727 = true :=
  boundedSieve_of_children class_15_11727 class_15_28111

private theorem class_13_3535 :
    boundedSieve 434 1000 11 13 3535 = true :=
  boundedSieve_of_children class_14_3535 class_14_11727

private theorem class_12_3535 :
    boundedSieve 434 1000 12 12 3535 = true :=
  boundedSieve_of_children class_13_3535 class_13_7631

private theorem class_11_1487 :
    boundedSieve 434 1000 13 11 1487 = true :=
  boundedSieve_of_children class_12_1487 class_12_3535

private theorem class_10_463 :
    boundedSieve 434 1000 14 10 463 = true :=
  boundedSieve_of_children class_11_463 class_11_1487

private theorem singleton_448 : kallFrom (boundedSieve 434 1000 14 10) 448 1 = true :=
  kallFrom_single class_10_448

private theorem singleton_449 : kallFrom (boundedSieve 434 1000 14 10) 449 1 = true :=
  kallFrom_single class_10_449

private theorem range_448_450 : kallFrom (boundedSieve 434 1000 14 10) 448 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_448 singleton_449

private theorem singleton_450 : kallFrom (boundedSieve 434 1000 14 10) 450 1 = true :=
  kallFrom_single class_10_450

private theorem singleton_451 : kallFrom (boundedSieve 434 1000 14 10) 451 1 = true :=
  kallFrom_single class_10_451

private theorem range_450_452 : kallFrom (boundedSieve 434 1000 14 10) 450 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_450 singleton_451

private theorem range_448_452 : kallFrom (boundedSieve 434 1000 14 10) 448 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_448_450 range_450_452

private theorem singleton_452 : kallFrom (boundedSieve 434 1000 14 10) 452 1 = true :=
  kallFrom_single class_10_452

private theorem singleton_453 : kallFrom (boundedSieve 434 1000 14 10) 453 1 = true :=
  kallFrom_single class_10_453

private theorem range_452_454 : kallFrom (boundedSieve 434 1000 14 10) 452 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_452 singleton_453

private theorem singleton_454 : kallFrom (boundedSieve 434 1000 14 10) 454 1 = true :=
  kallFrom_single class_10_454

private theorem singleton_455 : kallFrom (boundedSieve 434 1000 14 10) 455 1 = true :=
  kallFrom_single class_10_455

private theorem range_454_456 : kallFrom (boundedSieve 434 1000 14 10) 454 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_454 singleton_455

private theorem range_452_456 : kallFrom (boundedSieve 434 1000 14 10) 452 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_452_454 range_454_456

private theorem range_448_456 : kallFrom (boundedSieve 434 1000 14 10) 448 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_448_452 range_452_456

private theorem singleton_456 : kallFrom (boundedSieve 434 1000 14 10) 456 1 = true :=
  kallFrom_single class_10_456

private theorem singleton_457 : kallFrom (boundedSieve 434 1000 14 10) 457 1 = true :=
  kallFrom_single class_10_457

private theorem range_456_458 : kallFrom (boundedSieve 434 1000 14 10) 456 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_456 singleton_457

private theorem singleton_458 : kallFrom (boundedSieve 434 1000 14 10) 458 1 = true :=
  kallFrom_single class_10_458

private theorem singleton_459 : kallFrom (boundedSieve 434 1000 14 10) 459 1 = true :=
  kallFrom_single class_10_459

private theorem range_458_460 : kallFrom (boundedSieve 434 1000 14 10) 458 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_458 singleton_459

private theorem range_456_460 : kallFrom (boundedSieve 434 1000 14 10) 456 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_456_458 range_458_460

private theorem singleton_460 : kallFrom (boundedSieve 434 1000 14 10) 460 1 = true :=
  kallFrom_single class_10_460

private theorem singleton_461 : kallFrom (boundedSieve 434 1000 14 10) 461 1 = true :=
  kallFrom_single class_10_461

private theorem range_460_462 : kallFrom (boundedSieve 434 1000 14 10) 460 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_460 singleton_461

private theorem singleton_462 : kallFrom (boundedSieve 434 1000 14 10) 462 1 = true :=
  kallFrom_single class_10_462

private theorem singleton_463 : kallFrom (boundedSieve 434 1000 14 10) 463 1 = true :=
  kallFrom_single class_10_463

private theorem range_462_464 : kallFrom (boundedSieve 434 1000 14 10) 462 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_462 singleton_463

private theorem range_460_464 : kallFrom (boundedSieve 434 1000 14 10) 460 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_460_462 range_462_464

private theorem range_456_464 : kallFrom (boundedSieve 434 1000 14 10) 456 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_456_460 range_460_464

private theorem range_448_464 : kallFrom (boundedSieve 434 1000 14 10) 448 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_448_456 range_456_464

theorem block_448_464 : kallFrom (boundedSieve 434 1000 14 10) 448 16 = true := range_448_464

end Collatz.Certificate
