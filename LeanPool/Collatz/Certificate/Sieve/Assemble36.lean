/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1384
public import LeanPool.Collatz.Certificate.Sieve.Replay1385

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_576 : kallFrom (boundedSieve 434 1000 14 10) 576 1 = true :=
  kallFrom_single class_10_576

private theorem singleton_577 : kallFrom (boundedSieve 434 1000 14 10) 577 1 = true :=
  kallFrom_single class_10_577

private theorem range_576_578 : kallFrom (boundedSieve 434 1000 14 10) 576 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_576 singleton_577

private theorem singleton_578 : kallFrom (boundedSieve 434 1000 14 10) 578 1 = true :=
  kallFrom_single class_10_578

private theorem singleton_579 : kallFrom (boundedSieve 434 1000 14 10) 579 1 = true :=
  kallFrom_single class_10_579

private theorem range_578_580 : kallFrom (boundedSieve 434 1000 14 10) 578 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_578 singleton_579

private theorem range_576_580 : kallFrom (boundedSieve 434 1000 14 10) 576 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_576_578 range_578_580

private theorem singleton_580 : kallFrom (boundedSieve 434 1000 14 10) 580 1 = true :=
  kallFrom_single class_10_580

private theorem singleton_581 : kallFrom (boundedSieve 434 1000 14 10) 581 1 = true :=
  kallFrom_single class_10_581

private theorem range_580_582 : kallFrom (boundedSieve 434 1000 14 10) 580 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_580 singleton_581

private theorem singleton_582 : kallFrom (boundedSieve 434 1000 14 10) 582 1 = true :=
  kallFrom_single class_10_582

private theorem singleton_583 : kallFrom (boundedSieve 434 1000 14 10) 583 1 = true :=
  kallFrom_single class_10_583

private theorem range_582_584 : kallFrom (boundedSieve 434 1000 14 10) 582 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_582 singleton_583

private theorem range_580_584 : kallFrom (boundedSieve 434 1000 14 10) 580 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_580_582 range_582_584

private theorem range_576_584 : kallFrom (boundedSieve 434 1000 14 10) 576 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_576_580 range_580_584

private theorem singleton_584 : kallFrom (boundedSieve 434 1000 14 10) 584 1 = true :=
  kallFrom_single class_10_584

private theorem singleton_585 : kallFrom (boundedSieve 434 1000 14 10) 585 1 = true :=
  kallFrom_single class_10_585

private theorem range_584_586 : kallFrom (boundedSieve 434 1000 14 10) 584 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_584 singleton_585

private theorem singleton_586 : kallFrom (boundedSieve 434 1000 14 10) 586 1 = true :=
  kallFrom_single class_10_586

private theorem singleton_587 : kallFrom (boundedSieve 434 1000 14 10) 587 1 = true :=
  kallFrom_single class_10_587

private theorem range_586_588 : kallFrom (boundedSieve 434 1000 14 10) 586 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_586 singleton_587

private theorem range_584_588 : kallFrom (boundedSieve 434 1000 14 10) 584 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_584_586 range_586_588

private theorem singleton_588 : kallFrom (boundedSieve 434 1000 14 10) 588 1 = true :=
  kallFrom_single class_10_588

private theorem singleton_589 : kallFrom (boundedSieve 434 1000 14 10) 589 1 = true :=
  kallFrom_single class_10_589

private theorem range_588_590 : kallFrom (boundedSieve 434 1000 14 10) 588 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_588 singleton_589

private theorem singleton_590 : kallFrom (boundedSieve 434 1000 14 10) 590 1 = true :=
  kallFrom_single class_10_590

private theorem singleton_591 : kallFrom (boundedSieve 434 1000 14 10) 591 1 = true :=
  kallFrom_single class_10_591

private theorem range_590_592 : kallFrom (boundedSieve 434 1000 14 10) 590 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_590 singleton_591

private theorem range_588_592 : kallFrom (boundedSieve 434 1000 14 10) 588 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_588_590 range_590_592

private theorem range_584_592 : kallFrom (boundedSieve 434 1000 14 10) 584 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_584_588 range_588_592

private theorem range_576_592 : kallFrom (boundedSieve 434 1000 14 10) 576 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_576_584 range_584_592

theorem block_576_592 : kallFrom (boundedSieve 434 1000 14 10) 576 16 = true := range_576_592

end Collatz.Certificate
