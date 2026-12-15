/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0880
public import LeanPool.Collatz.Certificate.Sieve.Replay0881
public import LeanPool.Collatz.Certificate.Sieve.Replay0882
public import LeanPool.Collatz.Certificate.Sieve.Replay0883
public import LeanPool.Collatz.Certificate.Sieve.Replay0884
public import LeanPool.Collatz.Certificate.Sieve.Replay0885
public import LeanPool.Collatz.Certificate.Sieve.Replay0886
public import LeanPool.Collatz.Certificate.Sieve.Replay0887
public import LeanPool.Collatz.Certificate.Sieve.Replay0888
public import LeanPool.Collatz.Certificate.Sieve.Replay0889
public import LeanPool.Collatz.Certificate.Sieve.Replay0890
public import LeanPool.Collatz.Certificate.Sieve.Replay0891
public import LeanPool.Collatz.Certificate.Sieve.Replay0892
public import LeanPool.Collatz.Certificate.Sieve.Replay0893
public import LeanPool.Collatz.Certificate.Sieve.Replay0894
public import LeanPool.Collatz.Certificate.Sieve.Replay0895
public import LeanPool.Collatz.Certificate.Sieve.Replay0896
public import LeanPool.Collatz.Certificate.Sieve.Replay0897
public import LeanPool.Collatz.Certificate.Sieve.Replay0898
public import LeanPool.Collatz.Certificate.Sieve.Replay0899
public import LeanPool.Collatz.Certificate.Sieve.Replay0900
public import LeanPool.Collatz.Certificate.Sieve.Replay0901
public import LeanPool.Collatz.Certificate.Sieve.Replay0902
public import LeanPool.Collatz.Certificate.Sieve.Replay0903
public import LeanPool.Collatz.Certificate.Sieve.Replay0904
public import LeanPool.Collatz.Certificate.Sieve.Replay0905
public import LeanPool.Collatz.Certificate.Sieve.Replay0906
public import LeanPool.Collatz.Certificate.Sieve.Replay0907
public import LeanPool.Collatz.Certificate.Sieve.Replay0908
public import LeanPool.Collatz.Certificate.Sieve.Replay0909
public import LeanPool.Collatz.Certificate.Sieve.Replay0910
public import LeanPool.Collatz.Certificate.Sieve.Replay0911
public import LeanPool.Collatz.Certificate.Sieve.Replay0912
public import LeanPool.Collatz.Certificate.Sieve.Replay0913
public import LeanPool.Collatz.Certificate.Sieve.Replay0914
public import LeanPool.Collatz.Certificate.Sieve.Replay0915
public import LeanPool.Collatz.Certificate.Sieve.Replay0916
public import LeanPool.Collatz.Certificate.Sieve.Replay0917
public import LeanPool.Collatz.Certificate.Sieve.Replay0918
public import LeanPool.Collatz.Certificate.Sieve.Replay0919
public import LeanPool.Collatz.Certificate.Sieve.Replay0920
public import LeanPool.Collatz.Certificate.Sieve.Replay0921
public import LeanPool.Collatz.Certificate.Sieve.Replay0922
public import LeanPool.Collatz.Certificate.Sieve.Replay0923
public import LeanPool.Collatz.Certificate.Sieve.Replay0924
public import LeanPool.Collatz.Certificate.Sieve.Replay0925
public import LeanPool.Collatz.Certificate.Sieve.Replay0926
public import LeanPool.Collatz.Certificate.Sieve.Replay0927

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_57703 :
    boundedSieve 434 1000 8 16 57703 = true :=
  boundedSieve_of_children class_17_57703 class_17_123239

private theorem class_15_24935 :
    boundedSieve 434 1000 9 15 24935 = true :=
  boundedSieve_of_children class_16_24935 class_16_57703

private theorem class_14_8551 :
    boundedSieve 434 1000 10 14 8551 = true :=
  boundedSieve_of_children class_15_8551 class_15_24935

private theorem class_13_359 :
    boundedSieve 434 1000 11 13 359 = true :=
  boundedSieve_of_children class_14_359 class_14_8551

private theorem class_12_359 :
    boundedSieve 434 1000 12 12 359 = true :=
  boundedSieve_of_children class_13_359 class_13_4455

private theorem class_16_51559 :
    boundedSieve 434 1000 8 16 51559 = true :=
  boundedSieve_of_children class_17_51559 class_17_117095

private theorem class_15_18791 :
    boundedSieve 434 1000 9 15 18791 = true :=
  boundedSieve_of_children class_16_18791 class_16_51559

private theorem class_14_2407 :
    boundedSieve 434 1000 10 14 2407 = true :=
  boundedSieve_of_children class_15_2407 class_15_18791

private theorem class_16_10599 :
    boundedSieve 434 1000 8 16 10599 = true :=
  boundedSieve_of_children class_17_10599 class_17_76135

private theorem class_15_10599 :
    boundedSieve 434 1000 9 15 10599 = true :=
  boundedSieve_of_children class_16_10599 class_16_43367

private theorem class_16_26983 :
    boundedSieve 434 1000 8 16 26983 = true :=
  boundedSieve_of_children class_17_26983 class_17_92519

private theorem class_16_59751 :
    boundedSieve 434 1000 8 16 59751 = true :=
  boundedSieve_of_children class_17_59751 class_17_125287

private theorem class_15_26983 :
    boundedSieve 434 1000 9 15 26983 = true :=
  boundedSieve_of_children class_16_26983 class_16_59751

private theorem class_14_10599 :
    boundedSieve 434 1000 10 14 10599 = true :=
  boundedSieve_of_children class_15_10599 class_15_26983

private theorem class_13_2407 :
    boundedSieve 434 1000 11 13 2407 = true :=
  boundedSieve_of_children class_14_2407 class_14_10599

private theorem class_16_14695 :
    boundedSieve 434 1000 8 16 14695 = true :=
  boundedSieve_of_children class_17_14695 class_17_80231

private theorem class_15_14695 :
    boundedSieve 434 1000 9 15 14695 = true :=
  boundedSieve_of_children class_16_14695 class_16_47463

private theorem class_14_14695 :
    boundedSieve 434 1000 10 14 14695 = true :=
  boundedSieve_of_children class_15_14695 class_15_31079

private theorem class_13_6503 :
    boundedSieve 434 1000 11 13 6503 = true :=
  boundedSieve_of_children class_14_6503 class_14_14695

private theorem class_12_2407 :
    boundedSieve 434 1000 12 12 2407 = true :=
  boundedSieve_of_children class_13_2407 class_13_6503

private theorem class_11_359 :
    boundedSieve 434 1000 13 11 359 = true :=
  boundedSieve_of_children class_12_359 class_12_2407

private theorem class_16_25959 :
    boundedSieve 434 1000 8 16 25959 = true :=
  boundedSieve_of_children class_17_25959 class_17_91495

private theorem class_15_25959 :
    boundedSieve 434 1000 9 15 25959 = true :=
  boundedSieve_of_children class_16_25959 class_16_58727

private theorem class_14_9575 :
    boundedSieve 434 1000 10 14 9575 = true :=
  boundedSieve_of_children class_15_9575 class_15_25959

private theorem class_13_1383 :
    boundedSieve 434 1000 11 13 1383 = true :=
  boundedSieve_of_children class_14_1383 class_14_9575

private theorem class_16_5479 :
    boundedSieve 434 1000 8 16 5479 = true :=
  boundedSieve_of_children class_17_5479 class_17_71015

private theorem class_16_38247 :
    boundedSieve 434 1000 8 16 38247 = true :=
  boundedSieve_of_children class_17_38247 class_17_103783

private theorem class_15_5479 :
    boundedSieve 434 1000 9 15 5479 = true :=
  boundedSieve_of_children class_16_5479 class_16_38247

private theorem class_16_21863 :
    boundedSieve 434 1000 8 16 21863 = true :=
  boundedSieve_of_children class_17_21863 class_17_87399

private theorem class_15_21863 :
    boundedSieve 434 1000 9 15 21863 = true :=
  boundedSieve_of_children class_16_21863 class_16_54631

private theorem class_14_5479 :
    boundedSieve 434 1000 10 14 5479 = true :=
  boundedSieve_of_children class_15_5479 class_15_21863

private theorem class_16_62823 :
    boundedSieve 434 1000 8 16 62823 = true :=
  boundedSieve_of_children class_17_62823 class_17_128359

private theorem class_15_30055 :
    boundedSieve 434 1000 9 15 30055 = true :=
  boundedSieve_of_children class_16_30055 class_16_62823

private theorem class_14_13671 :
    boundedSieve 434 1000 10 14 13671 = true :=
  boundedSieve_of_children class_15_13671 class_15_30055

private theorem class_13_5479 :
    boundedSieve 434 1000 11 13 5479 = true :=
  boundedSieve_of_children class_14_5479 class_14_13671

private theorem class_12_1383 :
    boundedSieve 434 1000 12 12 1383 = true :=
  boundedSieve_of_children class_13_1383 class_13_5479

private theorem class_16_3431 :
    boundedSieve 434 1000 8 16 3431 = true :=
  boundedSieve_of_children class_17_3431 class_17_68967

private theorem class_16_36199 :
    boundedSieve 434 1000 8 16 36199 = true :=
  boundedSieve_of_children class_17_36199 class_17_101735

private theorem class_15_3431 :
    boundedSieve 434 1000 9 15 3431 = true :=
  boundedSieve_of_children class_16_3431 class_16_36199

private theorem class_16_19815 :
    boundedSieve 434 1000 8 16 19815 = true :=
  boundedSieve_of_children class_17_19815 class_17_85351

private theorem class_15_19815 :
    boundedSieve 434 1000 9 15 19815 = true :=
  boundedSieve_of_children class_16_19815 class_16_52583

private theorem class_14_3431 :
    boundedSieve 434 1000 10 14 3431 = true :=
  boundedSieve_of_children class_15_3431 class_15_19815

private theorem class_16_11623 :
    boundedSieve 434 1000 8 16 11623 = true :=
  boundedSieve_of_children class_17_11623 class_17_77159

private theorem class_16_44391 :
    boundedSieve 434 1000 8 16 44391 = true :=
  boundedSieve_of_children class_17_44391 class_17_109927

private theorem class_15_11623 :
    boundedSieve 434 1000 9 15 11623 = true :=
  boundedSieve_of_children class_16_11623 class_16_44391

private theorem class_16_28007 :
    boundedSieve 434 1000 8 16 28007 = true :=
  boundedSieve_of_children class_17_28007 class_17_93543

private theorem class_16_60775 :
    boundedSieve 434 1000 8 16 60775 = true :=
  boundedSieve_of_children class_17_60775 class_17_126311

private theorem class_15_28007 :
    boundedSieve 434 1000 9 15 28007 = true :=
  boundedSieve_of_children class_16_28007 class_16_60775

private theorem class_14_11623 :
    boundedSieve 434 1000 10 14 11623 = true :=
  boundedSieve_of_children class_15_11623 class_15_28007

private theorem class_13_3431 :
    boundedSieve 434 1000 11 13 3431 = true :=
  boundedSieve_of_children class_14_3431 class_14_11623

private theorem class_16_7527 :
    boundedSieve 434 1000 8 16 7527 = true :=
  boundedSieve_of_children class_17_7527 class_17_73063

private theorem class_15_7527 :
    boundedSieve 434 1000 9 15 7527 = true :=
  boundedSieve_of_children class_16_7527 class_16_40295

private theorem class_16_23911 :
    boundedSieve 434 1000 8 16 23911 = true :=
  boundedSieve_of_children class_17_23911 class_17_89447

private theorem class_16_56679 :
    boundedSieve 434 1000 8 16 56679 = true :=
  boundedSieve_of_children class_17_56679 class_17_122215

private theorem class_15_23911 :
    boundedSieve 434 1000 9 15 23911 = true :=
  boundedSieve_of_children class_16_23911 class_16_56679

private theorem class_14_7527 :
    boundedSieve 434 1000 10 14 7527 = true :=
  boundedSieve_of_children class_15_7527 class_15_23911

private theorem class_16_48487 :
    boundedSieve 434 1000 8 16 48487 = true :=
  boundedSieve_of_children class_17_48487 class_17_114023

private theorem class_15_15719 :
    boundedSieve 434 1000 9 15 15719 = true :=
  boundedSieve_of_children class_16_15719 class_16_48487

private theorem class_14_15719 :
    boundedSieve 434 1000 10 14 15719 = true :=
  boundedSieve_of_children class_15_15719 class_15_32103

private theorem class_13_7527 :
    boundedSieve 434 1000 11 13 7527 = true :=
  boundedSieve_of_children class_14_7527 class_14_15719

private theorem class_12_3431 :
    boundedSieve 434 1000 12 12 3431 = true :=
  boundedSieve_of_children class_13_3431 class_13_7527

private theorem class_11_1383 :
    boundedSieve 434 1000 13 11 1383 = true :=
  boundedSieve_of_children class_12_1383 class_12_3431

private theorem class_10_359 :
    boundedSieve 434 1000 14 10 359 = true :=
  boundedSieve_of_children class_11_359 class_11_1383

private theorem singleton_352 : kallFrom (boundedSieve 434 1000 14 10) 352 1 = true :=
  kallFrom_single class_10_352

private theorem singleton_353 : kallFrom (boundedSieve 434 1000 14 10) 353 1 = true :=
  kallFrom_single class_10_353

private theorem range_352_354 : kallFrom (boundedSieve 434 1000 14 10) 352 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_352 singleton_353

private theorem singleton_354 : kallFrom (boundedSieve 434 1000 14 10) 354 1 = true :=
  kallFrom_single class_10_354

private theorem singleton_355 : kallFrom (boundedSieve 434 1000 14 10) 355 1 = true :=
  kallFrom_single class_10_355

private theorem range_354_356 : kallFrom (boundedSieve 434 1000 14 10) 354 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_354 singleton_355

private theorem range_352_356 : kallFrom (boundedSieve 434 1000 14 10) 352 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_352_354 range_354_356

private theorem singleton_356 : kallFrom (boundedSieve 434 1000 14 10) 356 1 = true :=
  kallFrom_single class_10_356

private theorem singleton_357 : kallFrom (boundedSieve 434 1000 14 10) 357 1 = true :=
  kallFrom_single class_10_357

private theorem range_356_358 : kallFrom (boundedSieve 434 1000 14 10) 356 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_356 singleton_357

private theorem singleton_358 : kallFrom (boundedSieve 434 1000 14 10) 358 1 = true :=
  kallFrom_single class_10_358

private theorem singleton_359 : kallFrom (boundedSieve 434 1000 14 10) 359 1 = true :=
  kallFrom_single class_10_359

private theorem range_358_360 : kallFrom (boundedSieve 434 1000 14 10) 358 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_358 singleton_359

private theorem range_356_360 : kallFrom (boundedSieve 434 1000 14 10) 356 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_356_358 range_358_360

private theorem range_352_360 : kallFrom (boundedSieve 434 1000 14 10) 352 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_352_356 range_356_360

private theorem singleton_360 : kallFrom (boundedSieve 434 1000 14 10) 360 1 = true :=
  kallFrom_single class_10_360

private theorem singleton_361 : kallFrom (boundedSieve 434 1000 14 10) 361 1 = true :=
  kallFrom_single class_10_361

private theorem range_360_362 : kallFrom (boundedSieve 434 1000 14 10) 360 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_360 singleton_361

private theorem singleton_362 : kallFrom (boundedSieve 434 1000 14 10) 362 1 = true :=
  kallFrom_single class_10_362

private theorem singleton_363 : kallFrom (boundedSieve 434 1000 14 10) 363 1 = true :=
  kallFrom_single class_10_363

private theorem range_362_364 : kallFrom (boundedSieve 434 1000 14 10) 362 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_362 singleton_363

private theorem range_360_364 : kallFrom (boundedSieve 434 1000 14 10) 360 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_360_362 range_362_364

private theorem singleton_364 : kallFrom (boundedSieve 434 1000 14 10) 364 1 = true :=
  kallFrom_single class_10_364

private theorem singleton_365 : kallFrom (boundedSieve 434 1000 14 10) 365 1 = true :=
  kallFrom_single class_10_365

private theorem range_364_366 : kallFrom (boundedSieve 434 1000 14 10) 364 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_364 singleton_365

private theorem singleton_366 : kallFrom (boundedSieve 434 1000 14 10) 366 1 = true :=
  kallFrom_single class_10_366

private theorem singleton_367 : kallFrom (boundedSieve 434 1000 14 10) 367 1 = true :=
  kallFrom_single class_10_367

private theorem range_366_368 : kallFrom (boundedSieve 434 1000 14 10) 366 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_366 singleton_367

private theorem range_364_368 : kallFrom (boundedSieve 434 1000 14 10) 364 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_364_366 range_366_368

private theorem range_360_368 : kallFrom (boundedSieve 434 1000 14 10) 360 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_360_364 range_364_368

private theorem range_352_368 : kallFrom (boundedSieve 434 1000 14 10) 352 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_352_360 range_360_368

theorem block_352_368 : kallFrom (boundedSieve 434 1000 14 10) 352 16 = true := range_352_368

end Collatz.Certificate
