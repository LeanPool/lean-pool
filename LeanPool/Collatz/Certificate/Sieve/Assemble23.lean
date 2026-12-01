/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0927
public import LeanPool.Collatz.Certificate.Sieve.Replay0928
public import LeanPool.Collatz.Certificate.Sieve.Replay0929
public import LeanPool.Collatz.Certificate.Sieve.Replay0930
public import LeanPool.Collatz.Certificate.Sieve.Replay0931
public import LeanPool.Collatz.Certificate.Sieve.Replay0932
public import LeanPool.Collatz.Certificate.Sieve.Replay0933
public import LeanPool.Collatz.Certificate.Sieve.Replay0934
public import LeanPool.Collatz.Certificate.Sieve.Replay0935
public import LeanPool.Collatz.Certificate.Sieve.Replay0936
public import LeanPool.Collatz.Certificate.Sieve.Replay0937
public import LeanPool.Collatz.Certificate.Sieve.Replay0938
public import LeanPool.Collatz.Certificate.Sieve.Replay0939
public import LeanPool.Collatz.Certificate.Sieve.Replay0940
public import LeanPool.Collatz.Certificate.Sieve.Replay0941
public import LeanPool.Collatz.Certificate.Sieve.Replay0942
public import LeanPool.Collatz.Certificate.Sieve.Replay0943
public import LeanPool.Collatz.Certificate.Sieve.Replay0944
public import LeanPool.Collatz.Certificate.Sieve.Replay0945
public import LeanPool.Collatz.Certificate.Sieve.Replay0946

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_31103 :
    boundedSieve 434 1000 8 16 31103 = true :=
  boundedSieve_of_children class_17_31103 class_17_96639

private theorem class_15_31103 :
    boundedSieve 434 1000 9 15 31103 = true :=
  boundedSieve_of_children class_16_31103 class_16_63871

private theorem class_14_14719 :
    boundedSieve 434 1000 10 14 14719 = true :=
  boundedSieve_of_children class_15_14719 class_15_31103

private theorem class_13_6527 :
    boundedSieve 434 1000 11 13 6527 = true :=
  boundedSieve_of_children class_14_6527 class_14_14719

private theorem class_12_2431 :
    boundedSieve 434 1000 12 12 2431 = true :=
  boundedSieve_of_children class_13_2431 class_13_6527

private theorem class_11_383 :
    boundedSieve 434 1000 13 11 383 = true :=
  boundedSieve_of_children class_12_383 class_12_2431

private theorem class_16_1407 :
    boundedSieve 434 1000 8 16 1407 = true :=
  boundedSieve_of_children class_17_1407 class_17_66943

private theorem class_16_34175 :
    boundedSieve 434 1000 8 16 34175 = true :=
  boundedSieve_of_children class_17_34175 class_17_99711

private theorem class_15_1407 :
    boundedSieve 434 1000 9 15 1407 = true :=
  boundedSieve_of_children class_16_1407 class_16_34175

private theorem class_16_17791 :
    boundedSieve 434 1000 8 16 17791 = true :=
  boundedSieve_of_children class_17_17791 class_17_83327

private theorem class_15_17791 :
    boundedSieve 434 1000 9 15 17791 = true :=
  boundedSieve_of_children class_16_17791 class_16_50559

private theorem class_14_1407 :
    boundedSieve 434 1000 10 14 1407 = true :=
  boundedSieve_of_children class_15_1407 class_15_17791

private theorem class_16_58751 :
    boundedSieve 434 1000 8 16 58751 = true :=
  boundedSieve_of_children class_17_58751 class_17_124287

private theorem class_15_25983 :
    boundedSieve 434 1000 9 15 25983 = true :=
  boundedSieve_of_children class_16_25983 class_16_58751

private theorem class_14_9599 :
    boundedSieve 434 1000 10 14 9599 = true :=
  boundedSieve_of_children class_15_9599 class_15_25983

private theorem class_13_1407 :
    boundedSieve 434 1000 11 13 1407 = true :=
  boundedSieve_of_children class_14_1407 class_14_9599

private theorem class_16_21887 :
    boundedSieve 434 1000 8 16 21887 = true :=
  boundedSieve_of_children class_17_21887 class_17_87423

private theorem class_15_21887 :
    boundedSieve 434 1000 9 15 21887 = true :=
  boundedSieve_of_children class_16_21887 class_16_54655

private theorem class_14_5503 :
    boundedSieve 434 1000 10 14 5503 = true :=
  boundedSieve_of_children class_15_5503 class_15_21887

private theorem class_13_5503 :
    boundedSieve 434 1000 11 13 5503 = true :=
  boundedSieve_of_children class_14_5503 class_14_13695

private theorem class_12_1407 :
    boundedSieve 434 1000 12 12 1407 = true :=
  boundedSieve_of_children class_13_1407 class_13_5503

private theorem class_16_64895 :
    boundedSieve 434 1000 8 16 64895 = true :=
  boundedSieve_of_children class_17_64895 class_17_130431

private theorem class_15_32127 :
    boundedSieve 434 1000 9 15 32127 = true :=
  boundedSieve_of_children class_16_32127 class_16_64895

private theorem class_14_15743 :
    boundedSieve 434 1000 10 14 15743 = true :=
  boundedSieve_of_children class_15_15743 class_15_32127

private theorem class_13_7551 :
    boundedSieve 434 1000 11 13 7551 = true :=
  boundedSieve_of_children class_14_7551 class_14_15743

private theorem class_12_3455 :
    boundedSieve 434 1000 12 12 3455 = true :=
  boundedSieve_of_children class_13_3455 class_13_7551

private theorem class_11_1407 :
    boundedSieve 434 1000 13 11 1407 = true :=
  boundedSieve_of_children class_12_1407 class_12_3455

private theorem class_10_383 :
    boundedSieve 434 1000 14 10 383 = true :=
  boundedSieve_of_children class_11_383 class_11_1407

private theorem singleton_368 : kallFrom (boundedSieve 434 1000 14 10) 368 1 = true :=
  kallFrom_single class_10_368

private theorem singleton_369 : kallFrom (boundedSieve 434 1000 14 10) 369 1 = true :=
  kallFrom_single class_10_369

private theorem range_368_370 : kallFrom (boundedSieve 434 1000 14 10) 368 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_368 singleton_369

private theorem singleton_370 : kallFrom (boundedSieve 434 1000 14 10) 370 1 = true :=
  kallFrom_single class_10_370

private theorem singleton_371 : kallFrom (boundedSieve 434 1000 14 10) 371 1 = true :=
  kallFrom_single class_10_371

private theorem range_370_372 : kallFrom (boundedSieve 434 1000 14 10) 370 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_370 singleton_371

private theorem range_368_372 : kallFrom (boundedSieve 434 1000 14 10) 368 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_368_370 range_370_372

private theorem singleton_372 : kallFrom (boundedSieve 434 1000 14 10) 372 1 = true :=
  kallFrom_single class_10_372

private theorem singleton_373 : kallFrom (boundedSieve 434 1000 14 10) 373 1 = true :=
  kallFrom_single class_10_373

private theorem range_372_374 : kallFrom (boundedSieve 434 1000 14 10) 372 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_372 singleton_373

private theorem singleton_374 : kallFrom (boundedSieve 434 1000 14 10) 374 1 = true :=
  kallFrom_single class_10_374

private theorem singleton_375 : kallFrom (boundedSieve 434 1000 14 10) 375 1 = true :=
  kallFrom_single class_10_375

private theorem range_374_376 : kallFrom (boundedSieve 434 1000 14 10) 374 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_374 singleton_375

private theorem range_372_376 : kallFrom (boundedSieve 434 1000 14 10) 372 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_372_374 range_374_376

private theorem range_368_376 : kallFrom (boundedSieve 434 1000 14 10) 368 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_368_372 range_372_376

private theorem singleton_376 : kallFrom (boundedSieve 434 1000 14 10) 376 1 = true :=
  kallFrom_single class_10_376

private theorem singleton_377 : kallFrom (boundedSieve 434 1000 14 10) 377 1 = true :=
  kallFrom_single class_10_377

private theorem range_376_378 : kallFrom (boundedSieve 434 1000 14 10) 376 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_376 singleton_377

private theorem singleton_378 : kallFrom (boundedSieve 434 1000 14 10) 378 1 = true :=
  kallFrom_single class_10_378

private theorem singleton_379 : kallFrom (boundedSieve 434 1000 14 10) 379 1 = true :=
  kallFrom_single class_10_379

private theorem range_378_380 : kallFrom (boundedSieve 434 1000 14 10) 378 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_378 singleton_379

private theorem range_376_380 : kallFrom (boundedSieve 434 1000 14 10) 376 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_376_378 range_378_380

private theorem singleton_380 : kallFrom (boundedSieve 434 1000 14 10) 380 1 = true :=
  kallFrom_single class_10_380

private theorem singleton_381 : kallFrom (boundedSieve 434 1000 14 10) 381 1 = true :=
  kallFrom_single class_10_381

private theorem range_380_382 : kallFrom (boundedSieve 434 1000 14 10) 380 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_380 singleton_381

private theorem singleton_382 : kallFrom (boundedSieve 434 1000 14 10) 382 1 = true :=
  kallFrom_single class_10_382

private theorem singleton_383 : kallFrom (boundedSieve 434 1000 14 10) 383 1 = true :=
  kallFrom_single class_10_383

private theorem range_382_384 : kallFrom (boundedSieve 434 1000 14 10) 382 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_382 singleton_383

private theorem range_380_384 : kallFrom (boundedSieve 434 1000 14 10) 380 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_380_382 range_382_384

private theorem range_376_384 : kallFrom (boundedSieve 434 1000 14 10) 376 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_376_380 range_380_384

private theorem range_368_384 : kallFrom (boundedSieve 434 1000 14 10) 368 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_368_376 range_376_384

theorem block_368_384 : kallFrom (boundedSieve 434 1000 14 10) 368 16 = true := range_368_384

end Collatz.Certificate
