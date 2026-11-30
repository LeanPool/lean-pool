/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1301

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_512 : kallFrom (boundedSieve 434 1000 14 10) 512 1 = true :=
  kallFrom_single class_10_512

private theorem singleton_513 : kallFrom (boundedSieve 434 1000 14 10) 513 1 = true :=
  kallFrom_single class_10_513

private theorem range_512_514 : kallFrom (boundedSieve 434 1000 14 10) 512 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_512 singleton_513

private theorem singleton_514 : kallFrom (boundedSieve 434 1000 14 10) 514 1 = true :=
  kallFrom_single class_10_514

private theorem singleton_515 : kallFrom (boundedSieve 434 1000 14 10) 515 1 = true :=
  kallFrom_single class_10_515

private theorem range_514_516 : kallFrom (boundedSieve 434 1000 14 10) 514 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_514 singleton_515

private theorem range_512_516 : kallFrom (boundedSieve 434 1000 14 10) 512 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_512_514 range_514_516

private theorem singleton_516 : kallFrom (boundedSieve 434 1000 14 10) 516 1 = true :=
  kallFrom_single class_10_516

private theorem singleton_517 : kallFrom (boundedSieve 434 1000 14 10) 517 1 = true :=
  kallFrom_single class_10_517

private theorem range_516_518 : kallFrom (boundedSieve 434 1000 14 10) 516 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_516 singleton_517

private theorem singleton_518 : kallFrom (boundedSieve 434 1000 14 10) 518 1 = true :=
  kallFrom_single class_10_518

private theorem singleton_519 : kallFrom (boundedSieve 434 1000 14 10) 519 1 = true :=
  kallFrom_single class_10_519

private theorem range_518_520 : kallFrom (boundedSieve 434 1000 14 10) 518 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_518 singleton_519

private theorem range_516_520 : kallFrom (boundedSieve 434 1000 14 10) 516 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_516_518 range_518_520

private theorem range_512_520 : kallFrom (boundedSieve 434 1000 14 10) 512 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_512_516 range_516_520

private theorem singleton_520 : kallFrom (boundedSieve 434 1000 14 10) 520 1 = true :=
  kallFrom_single class_10_520

private theorem singleton_521 : kallFrom (boundedSieve 434 1000 14 10) 521 1 = true :=
  kallFrom_single class_10_521

private theorem range_520_522 : kallFrom (boundedSieve 434 1000 14 10) 520 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_520 singleton_521

private theorem singleton_522 : kallFrom (boundedSieve 434 1000 14 10) 522 1 = true :=
  kallFrom_single class_10_522

private theorem singleton_523 : kallFrom (boundedSieve 434 1000 14 10) 523 1 = true :=
  kallFrom_single class_10_523

private theorem range_522_524 : kallFrom (boundedSieve 434 1000 14 10) 522 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_522 singleton_523

private theorem range_520_524 : kallFrom (boundedSieve 434 1000 14 10) 520 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_520_522 range_522_524

private theorem singleton_524 : kallFrom (boundedSieve 434 1000 14 10) 524 1 = true :=
  kallFrom_single class_10_524

private theorem singleton_525 : kallFrom (boundedSieve 434 1000 14 10) 525 1 = true :=
  kallFrom_single class_10_525

private theorem range_524_526 : kallFrom (boundedSieve 434 1000 14 10) 524 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_524 singleton_525

private theorem singleton_526 : kallFrom (boundedSieve 434 1000 14 10) 526 1 = true :=
  kallFrom_single class_10_526

private theorem singleton_527 : kallFrom (boundedSieve 434 1000 14 10) 527 1 = true :=
  kallFrom_single class_10_527

private theorem range_526_528 : kallFrom (boundedSieve 434 1000 14 10) 526 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_526 singleton_527

private theorem range_524_528 : kallFrom (boundedSieve 434 1000 14 10) 524 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_524_526 range_526_528

private theorem range_520_528 : kallFrom (boundedSieve 434 1000 14 10) 520 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_520_524 range_524_528

private theorem range_512_528 : kallFrom (boundedSieve 434 1000 14 10) 512 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_512_520 range_520_528

theorem block_512_528 : kallFrom (boundedSieve 434 1000 14 10) 512 16 = true := range_512_528

end Collatz.Certificate
