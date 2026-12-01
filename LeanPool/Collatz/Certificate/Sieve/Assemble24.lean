/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0946

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_384 : kallFrom (boundedSieve 434 1000 14 10) 384 1 = true :=
  kallFrom_single class_10_384

private theorem singleton_385 : kallFrom (boundedSieve 434 1000 14 10) 385 1 = true :=
  kallFrom_single class_10_385

private theorem range_384_386 : kallFrom (boundedSieve 434 1000 14 10) 384 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_384 singleton_385

private theorem singleton_386 : kallFrom (boundedSieve 434 1000 14 10) 386 1 = true :=
  kallFrom_single class_10_386

private theorem singleton_387 : kallFrom (boundedSieve 434 1000 14 10) 387 1 = true :=
  kallFrom_single class_10_387

private theorem range_386_388 : kallFrom (boundedSieve 434 1000 14 10) 386 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_386 singleton_387

private theorem range_384_388 : kallFrom (boundedSieve 434 1000 14 10) 384 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_384_386 range_386_388

private theorem singleton_388 : kallFrom (boundedSieve 434 1000 14 10) 388 1 = true :=
  kallFrom_single class_10_388

private theorem singleton_389 : kallFrom (boundedSieve 434 1000 14 10) 389 1 = true :=
  kallFrom_single class_10_389

private theorem range_388_390 : kallFrom (boundedSieve 434 1000 14 10) 388 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_388 singleton_389

private theorem singleton_390 : kallFrom (boundedSieve 434 1000 14 10) 390 1 = true :=
  kallFrom_single class_10_390

private theorem singleton_391 : kallFrom (boundedSieve 434 1000 14 10) 391 1 = true :=
  kallFrom_single class_10_391

private theorem range_390_392 : kallFrom (boundedSieve 434 1000 14 10) 390 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_390 singleton_391

private theorem range_388_392 : kallFrom (boundedSieve 434 1000 14 10) 388 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_388_390 range_390_392

private theorem range_384_392 : kallFrom (boundedSieve 434 1000 14 10) 384 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_384_388 range_388_392

private theorem singleton_392 : kallFrom (boundedSieve 434 1000 14 10) 392 1 = true :=
  kallFrom_single class_10_392

private theorem singleton_393 : kallFrom (boundedSieve 434 1000 14 10) 393 1 = true :=
  kallFrom_single class_10_393

private theorem range_392_394 : kallFrom (boundedSieve 434 1000 14 10) 392 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_392 singleton_393

private theorem singleton_394 : kallFrom (boundedSieve 434 1000 14 10) 394 1 = true :=
  kallFrom_single class_10_394

private theorem singleton_395 : kallFrom (boundedSieve 434 1000 14 10) 395 1 = true :=
  kallFrom_single class_10_395

private theorem range_394_396 : kallFrom (boundedSieve 434 1000 14 10) 394 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_394 singleton_395

private theorem range_392_396 : kallFrom (boundedSieve 434 1000 14 10) 392 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_392_394 range_394_396

private theorem singleton_396 : kallFrom (boundedSieve 434 1000 14 10) 396 1 = true :=
  kallFrom_single class_10_396

private theorem singleton_397 : kallFrom (boundedSieve 434 1000 14 10) 397 1 = true :=
  kallFrom_single class_10_397

private theorem range_396_398 : kallFrom (boundedSieve 434 1000 14 10) 396 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_396 singleton_397

private theorem singleton_398 : kallFrom (boundedSieve 434 1000 14 10) 398 1 = true :=
  kallFrom_single class_10_398

private theorem singleton_399 : kallFrom (boundedSieve 434 1000 14 10) 399 1 = true :=
  kallFrom_single class_10_399

private theorem range_398_400 : kallFrom (boundedSieve 434 1000 14 10) 398 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_398 singleton_399

private theorem range_396_400 : kallFrom (boundedSieve 434 1000 14 10) 396 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_396_398 range_398_400

private theorem range_392_400 : kallFrom (boundedSieve 434 1000 14 10) 392 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_392_396 range_396_400

private theorem range_384_400 : kallFrom (boundedSieve 434 1000 14 10) 384 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_384_392 range_392_400

theorem block_384_400 : kallFrom (boundedSieve 434 1000 14 10) 384 16 = true := range_384_400

end Collatz.Certificate
