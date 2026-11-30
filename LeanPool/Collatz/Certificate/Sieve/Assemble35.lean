/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1384

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_560 : kallFrom (boundedSieve 434 1000 14 10) 560 1 = true :=
  kallFrom_single class_10_560

private theorem singleton_561 : kallFrom (boundedSieve 434 1000 14 10) 561 1 = true :=
  kallFrom_single class_10_561

private theorem range_560_562 : kallFrom (boundedSieve 434 1000 14 10) 560 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_560 singleton_561

private theorem singleton_562 : kallFrom (boundedSieve 434 1000 14 10) 562 1 = true :=
  kallFrom_single class_10_562

private theorem singleton_563 : kallFrom (boundedSieve 434 1000 14 10) 563 1 = true :=
  kallFrom_single class_10_563

private theorem range_562_564 : kallFrom (boundedSieve 434 1000 14 10) 562 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_562 singleton_563

private theorem range_560_564 : kallFrom (boundedSieve 434 1000 14 10) 560 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_560_562 range_562_564

private theorem singleton_564 : kallFrom (boundedSieve 434 1000 14 10) 564 1 = true :=
  kallFrom_single class_10_564

private theorem singleton_565 : kallFrom (boundedSieve 434 1000 14 10) 565 1 = true :=
  kallFrom_single class_10_565

private theorem range_564_566 : kallFrom (boundedSieve 434 1000 14 10) 564 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_564 singleton_565

private theorem singleton_566 : kallFrom (boundedSieve 434 1000 14 10) 566 1 = true :=
  kallFrom_single class_10_566

private theorem singleton_567 : kallFrom (boundedSieve 434 1000 14 10) 567 1 = true :=
  kallFrom_single class_10_567

private theorem range_566_568 : kallFrom (boundedSieve 434 1000 14 10) 566 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_566 singleton_567

private theorem range_564_568 : kallFrom (boundedSieve 434 1000 14 10) 564 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_564_566 range_566_568

private theorem range_560_568 : kallFrom (boundedSieve 434 1000 14 10) 560 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_560_564 range_564_568

private theorem singleton_568 : kallFrom (boundedSieve 434 1000 14 10) 568 1 = true :=
  kallFrom_single class_10_568

private theorem singleton_569 : kallFrom (boundedSieve 434 1000 14 10) 569 1 = true :=
  kallFrom_single class_10_569

private theorem range_568_570 : kallFrom (boundedSieve 434 1000 14 10) 568 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_568 singleton_569

private theorem singleton_570 : kallFrom (boundedSieve 434 1000 14 10) 570 1 = true :=
  kallFrom_single class_10_570

private theorem singleton_571 : kallFrom (boundedSieve 434 1000 14 10) 571 1 = true :=
  kallFrom_single class_10_571

private theorem range_570_572 : kallFrom (boundedSieve 434 1000 14 10) 570 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_570 singleton_571

private theorem range_568_572 : kallFrom (boundedSieve 434 1000 14 10) 568 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_568_570 range_570_572

private theorem singleton_572 : kallFrom (boundedSieve 434 1000 14 10) 572 1 = true :=
  kallFrom_single class_10_572

private theorem singleton_573 : kallFrom (boundedSieve 434 1000 14 10) 573 1 = true :=
  kallFrom_single class_10_573

private theorem range_572_574 : kallFrom (boundedSieve 434 1000 14 10) 572 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_572 singleton_573

private theorem singleton_574 : kallFrom (boundedSieve 434 1000 14 10) 574 1 = true :=
  kallFrom_single class_10_574

private theorem singleton_575 : kallFrom (boundedSieve 434 1000 14 10) 575 1 = true :=
  kallFrom_single class_10_575

private theorem range_574_576 : kallFrom (boundedSieve 434 1000 14 10) 574 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_574 singleton_575

private theorem range_572_576 : kallFrom (boundedSieve 434 1000 14 10) 572 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_572_574 range_574_576

private theorem range_568_576 : kallFrom (boundedSieve 434 1000 14 10) 568 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_568_572 range_572_576

private theorem range_560_576 : kallFrom (boundedSieve 434 1000 14 10) 560 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_560_568 range_568_576

theorem block_560_576 : kallFrom (boundedSieve 434 1000 14 10) 560 16 = true := range_560_576

end Collatz.Certificate
