/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1011

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_416 : kallFrom (boundedSieve 434 1000 14 10) 416 1 = true :=
  kallFrom_single class_10_416

private theorem singleton_417 : kallFrom (boundedSieve 434 1000 14 10) 417 1 = true :=
  kallFrom_single class_10_417

private theorem range_416_418 : kallFrom (boundedSieve 434 1000 14 10) 416 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_416 singleton_417

private theorem singleton_418 : kallFrom (boundedSieve 434 1000 14 10) 418 1 = true :=
  kallFrom_single class_10_418

private theorem singleton_419 : kallFrom (boundedSieve 434 1000 14 10) 419 1 = true :=
  kallFrom_single class_10_419

private theorem range_418_420 : kallFrom (boundedSieve 434 1000 14 10) 418 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_418 singleton_419

private theorem range_416_420 : kallFrom (boundedSieve 434 1000 14 10) 416 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_416_418 range_418_420

private theorem singleton_420 : kallFrom (boundedSieve 434 1000 14 10) 420 1 = true :=
  kallFrom_single class_10_420

private theorem singleton_421 : kallFrom (boundedSieve 434 1000 14 10) 421 1 = true :=
  kallFrom_single class_10_421

private theorem range_420_422 : kallFrom (boundedSieve 434 1000 14 10) 420 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_420 singleton_421

private theorem singleton_422 : kallFrom (boundedSieve 434 1000 14 10) 422 1 = true :=
  kallFrom_single class_10_422

private theorem singleton_423 : kallFrom (boundedSieve 434 1000 14 10) 423 1 = true :=
  kallFrom_single class_10_423

private theorem range_422_424 : kallFrom (boundedSieve 434 1000 14 10) 422 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_422 singleton_423

private theorem range_420_424 : kallFrom (boundedSieve 434 1000 14 10) 420 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_420_422 range_422_424

private theorem range_416_424 : kallFrom (boundedSieve 434 1000 14 10) 416 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_416_420 range_420_424

private theorem singleton_424 : kallFrom (boundedSieve 434 1000 14 10) 424 1 = true :=
  kallFrom_single class_10_424

private theorem singleton_425 : kallFrom (boundedSieve 434 1000 14 10) 425 1 = true :=
  kallFrom_single class_10_425

private theorem range_424_426 : kallFrom (boundedSieve 434 1000 14 10) 424 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_424 singleton_425

private theorem singleton_426 : kallFrom (boundedSieve 434 1000 14 10) 426 1 = true :=
  kallFrom_single class_10_426

private theorem singleton_427 : kallFrom (boundedSieve 434 1000 14 10) 427 1 = true :=
  kallFrom_single class_10_427

private theorem range_426_428 : kallFrom (boundedSieve 434 1000 14 10) 426 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_426 singleton_427

private theorem range_424_428 : kallFrom (boundedSieve 434 1000 14 10) 424 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_424_426 range_426_428

private theorem singleton_428 : kallFrom (boundedSieve 434 1000 14 10) 428 1 = true :=
  kallFrom_single class_10_428

private theorem singleton_429 : kallFrom (boundedSieve 434 1000 14 10) 429 1 = true :=
  kallFrom_single class_10_429

private theorem range_428_430 : kallFrom (boundedSieve 434 1000 14 10) 428 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_428 singleton_429

private theorem singleton_430 : kallFrom (boundedSieve 434 1000 14 10) 430 1 = true :=
  kallFrom_single class_10_430

private theorem singleton_431 : kallFrom (boundedSieve 434 1000 14 10) 431 1 = true :=
  kallFrom_single class_10_431

private theorem range_430_432 : kallFrom (boundedSieve 434 1000 14 10) 430 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_430 singleton_431

private theorem range_428_432 : kallFrom (boundedSieve 434 1000 14 10) 428 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_428_430 range_430_432

private theorem range_424_432 : kallFrom (boundedSieve 434 1000 14 10) 424 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_424_428 range_428_432

private theorem range_416_432 : kallFrom (boundedSieve 434 1000 14 10) 416 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_416_424 range_424_432

theorem block_416_432 : kallFrom (boundedSieve 434 1000 14 10) 416 16 = true := range_416_432

end Collatz.Certificate
