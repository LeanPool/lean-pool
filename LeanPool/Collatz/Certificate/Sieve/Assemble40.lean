/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1515

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_640 : kallFrom (boundedSieve 434 1000 14 10) 640 1 = true :=
  kallFrom_single class_10_640

private theorem singleton_641 : kallFrom (boundedSieve 434 1000 14 10) 641 1 = true :=
  kallFrom_single class_10_641

private theorem range_640_642 : kallFrom (boundedSieve 434 1000 14 10) 640 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_640 singleton_641

private theorem singleton_642 : kallFrom (boundedSieve 434 1000 14 10) 642 1 = true :=
  kallFrom_single class_10_642

private theorem singleton_643 : kallFrom (boundedSieve 434 1000 14 10) 643 1 = true :=
  kallFrom_single class_10_643

private theorem range_642_644 : kallFrom (boundedSieve 434 1000 14 10) 642 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_642 singleton_643

private theorem range_640_644 : kallFrom (boundedSieve 434 1000 14 10) 640 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_640_642 range_642_644

private theorem singleton_644 : kallFrom (boundedSieve 434 1000 14 10) 644 1 = true :=
  kallFrom_single class_10_644

private theorem singleton_645 : kallFrom (boundedSieve 434 1000 14 10) 645 1 = true :=
  kallFrom_single class_10_645

private theorem range_644_646 : kallFrom (boundedSieve 434 1000 14 10) 644 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_644 singleton_645

private theorem singleton_646 : kallFrom (boundedSieve 434 1000 14 10) 646 1 = true :=
  kallFrom_single class_10_646

private theorem singleton_647 : kallFrom (boundedSieve 434 1000 14 10) 647 1 = true :=
  kallFrom_single class_10_647

private theorem range_646_648 : kallFrom (boundedSieve 434 1000 14 10) 646 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_646 singleton_647

private theorem range_644_648 : kallFrom (boundedSieve 434 1000 14 10) 644 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_644_646 range_646_648

private theorem range_640_648 : kallFrom (boundedSieve 434 1000 14 10) 640 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_640_644 range_644_648

private theorem singleton_648 : kallFrom (boundedSieve 434 1000 14 10) 648 1 = true :=
  kallFrom_single class_10_648

private theorem singleton_649 : kallFrom (boundedSieve 434 1000 14 10) 649 1 = true :=
  kallFrom_single class_10_649

private theorem range_648_650 : kallFrom (boundedSieve 434 1000 14 10) 648 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_648 singleton_649

private theorem singleton_650 : kallFrom (boundedSieve 434 1000 14 10) 650 1 = true :=
  kallFrom_single class_10_650

private theorem singleton_651 : kallFrom (boundedSieve 434 1000 14 10) 651 1 = true :=
  kallFrom_single class_10_651

private theorem range_650_652 : kallFrom (boundedSieve 434 1000 14 10) 650 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_650 singleton_651

private theorem range_648_652 : kallFrom (boundedSieve 434 1000 14 10) 648 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_648_650 range_650_652

private theorem singleton_652 : kallFrom (boundedSieve 434 1000 14 10) 652 1 = true :=
  kallFrom_single class_10_652

private theorem singleton_653 : kallFrom (boundedSieve 434 1000 14 10) 653 1 = true :=
  kallFrom_single class_10_653

private theorem range_652_654 : kallFrom (boundedSieve 434 1000 14 10) 652 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_652 singleton_653

private theorem singleton_654 : kallFrom (boundedSieve 434 1000 14 10) 654 1 = true :=
  kallFrom_single class_10_654

private theorem singleton_655 : kallFrom (boundedSieve 434 1000 14 10) 655 1 = true :=
  kallFrom_single class_10_655

private theorem range_654_656 : kallFrom (boundedSieve 434 1000 14 10) 654 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_654 singleton_655

private theorem range_652_656 : kallFrom (boundedSieve 434 1000 14 10) 652 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_652_654 range_654_656

private theorem range_648_656 : kallFrom (boundedSieve 434 1000 14 10) 648 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_648_652 range_652_656

private theorem range_640_656 : kallFrom (boundedSieve 434 1000 14 10) 640 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_640_648 range_648_656

theorem block_640_656 : kallFrom (boundedSieve 434 1000 14 10) 640 16 = true := range_640_656

end Collatz.Certificate
