/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0880

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_336 : kallFrom (boundedSieve 434 1000 14 10) 336 1 = true :=
  kallFrom_single class_10_336

private theorem singleton_337 : kallFrom (boundedSieve 434 1000 14 10) 337 1 = true :=
  kallFrom_single class_10_337

private theorem range_336_338 : kallFrom (boundedSieve 434 1000 14 10) 336 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_336 singleton_337

private theorem singleton_338 : kallFrom (boundedSieve 434 1000 14 10) 338 1 = true :=
  kallFrom_single class_10_338

private theorem singleton_339 : kallFrom (boundedSieve 434 1000 14 10) 339 1 = true :=
  kallFrom_single class_10_339

private theorem range_338_340 : kallFrom (boundedSieve 434 1000 14 10) 338 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_338 singleton_339

private theorem range_336_340 : kallFrom (boundedSieve 434 1000 14 10) 336 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_336_338 range_338_340

private theorem singleton_340 : kallFrom (boundedSieve 434 1000 14 10) 340 1 = true :=
  kallFrom_single class_10_340

private theorem singleton_341 : kallFrom (boundedSieve 434 1000 14 10) 341 1 = true :=
  kallFrom_single class_10_341

private theorem range_340_342 : kallFrom (boundedSieve 434 1000 14 10) 340 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_340 singleton_341

private theorem singleton_342 : kallFrom (boundedSieve 434 1000 14 10) 342 1 = true :=
  kallFrom_single class_10_342

private theorem singleton_343 : kallFrom (boundedSieve 434 1000 14 10) 343 1 = true :=
  kallFrom_single class_10_343

private theorem range_342_344 : kallFrom (boundedSieve 434 1000 14 10) 342 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_342 singleton_343

private theorem range_340_344 : kallFrom (boundedSieve 434 1000 14 10) 340 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_340_342 range_342_344

private theorem range_336_344 : kallFrom (boundedSieve 434 1000 14 10) 336 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_336_340 range_340_344

private theorem singleton_344 : kallFrom (boundedSieve 434 1000 14 10) 344 1 = true :=
  kallFrom_single class_10_344

private theorem singleton_345 : kallFrom (boundedSieve 434 1000 14 10) 345 1 = true :=
  kallFrom_single class_10_345

private theorem range_344_346 : kallFrom (boundedSieve 434 1000 14 10) 344 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_344 singleton_345

private theorem singleton_346 : kallFrom (boundedSieve 434 1000 14 10) 346 1 = true :=
  kallFrom_single class_10_346

private theorem singleton_347 : kallFrom (boundedSieve 434 1000 14 10) 347 1 = true :=
  kallFrom_single class_10_347

private theorem range_346_348 : kallFrom (boundedSieve 434 1000 14 10) 346 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_346 singleton_347

private theorem range_344_348 : kallFrom (boundedSieve 434 1000 14 10) 344 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_344_346 range_346_348

private theorem singleton_348 : kallFrom (boundedSieve 434 1000 14 10) 348 1 = true :=
  kallFrom_single class_10_348

private theorem singleton_349 : kallFrom (boundedSieve 434 1000 14 10) 349 1 = true :=
  kallFrom_single class_10_349

private theorem range_348_350 : kallFrom (boundedSieve 434 1000 14 10) 348 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_348 singleton_349

private theorem singleton_350 : kallFrom (boundedSieve 434 1000 14 10) 350 1 = true :=
  kallFrom_single class_10_350

private theorem singleton_351 : kallFrom (boundedSieve 434 1000 14 10) 351 1 = true :=
  kallFrom_single class_10_351

private theorem range_350_352 : kallFrom (boundedSieve 434 1000 14 10) 350 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_350 singleton_351

private theorem range_348_352 : kallFrom (boundedSieve 434 1000 14 10) 348 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_348_350 range_350_352

private theorem range_344_352 : kallFrom (boundedSieve 434 1000 14 10) 344 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_344_348 range_348_352

private theorem range_336_352 : kallFrom (boundedSieve 434 1000 14 10) 336 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_336_344 range_344_352

theorem block_336_352 : kallFrom (boundedSieve 434 1000 14 10) 336 16 = true := range_336_352

end Collatz.Certificate
