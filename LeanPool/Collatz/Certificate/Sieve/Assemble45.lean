/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1727

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_720 : kallFrom (boundedSieve 434 1000 14 10) 720 1 = true :=
  kallFrom_single class_10_720

private theorem singleton_721 : kallFrom (boundedSieve 434 1000 14 10) 721 1 = true :=
  kallFrom_single class_10_721

private theorem range_720_722 : kallFrom (boundedSieve 434 1000 14 10) 720 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_720 singleton_721

private theorem singleton_722 : kallFrom (boundedSieve 434 1000 14 10) 722 1 = true :=
  kallFrom_single class_10_722

private theorem singleton_723 : kallFrom (boundedSieve 434 1000 14 10) 723 1 = true :=
  kallFrom_single class_10_723

private theorem range_722_724 : kallFrom (boundedSieve 434 1000 14 10) 722 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_722 singleton_723

private theorem range_720_724 : kallFrom (boundedSieve 434 1000 14 10) 720 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_720_722 range_722_724

private theorem singleton_724 : kallFrom (boundedSieve 434 1000 14 10) 724 1 = true :=
  kallFrom_single class_10_724

private theorem singleton_725 : kallFrom (boundedSieve 434 1000 14 10) 725 1 = true :=
  kallFrom_single class_10_725

private theorem range_724_726 : kallFrom (boundedSieve 434 1000 14 10) 724 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_724 singleton_725

private theorem singleton_726 : kallFrom (boundedSieve 434 1000 14 10) 726 1 = true :=
  kallFrom_single class_10_726

private theorem singleton_727 : kallFrom (boundedSieve 434 1000 14 10) 727 1 = true :=
  kallFrom_single class_10_727

private theorem range_726_728 : kallFrom (boundedSieve 434 1000 14 10) 726 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_726 singleton_727

private theorem range_724_728 : kallFrom (boundedSieve 434 1000 14 10) 724 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_724_726 range_726_728

private theorem range_720_728 : kallFrom (boundedSieve 434 1000 14 10) 720 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_720_724 range_724_728

private theorem singleton_728 : kallFrom (boundedSieve 434 1000 14 10) 728 1 = true :=
  kallFrom_single class_10_728

private theorem singleton_729 : kallFrom (boundedSieve 434 1000 14 10) 729 1 = true :=
  kallFrom_single class_10_729

private theorem range_728_730 : kallFrom (boundedSieve 434 1000 14 10) 728 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_728 singleton_729

private theorem singleton_730 : kallFrom (boundedSieve 434 1000 14 10) 730 1 = true :=
  kallFrom_single class_10_730

private theorem singleton_731 : kallFrom (boundedSieve 434 1000 14 10) 731 1 = true :=
  kallFrom_single class_10_731

private theorem range_730_732 : kallFrom (boundedSieve 434 1000 14 10) 730 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_730 singleton_731

private theorem range_728_732 : kallFrom (boundedSieve 434 1000 14 10) 728 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_728_730 range_730_732

private theorem singleton_732 : kallFrom (boundedSieve 434 1000 14 10) 732 1 = true :=
  kallFrom_single class_10_732

private theorem singleton_733 : kallFrom (boundedSieve 434 1000 14 10) 733 1 = true :=
  kallFrom_single class_10_733

private theorem range_732_734 : kallFrom (boundedSieve 434 1000 14 10) 732 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_732 singleton_733

private theorem singleton_734 : kallFrom (boundedSieve 434 1000 14 10) 734 1 = true :=
  kallFrom_single class_10_734

private theorem singleton_735 : kallFrom (boundedSieve 434 1000 14 10) 735 1 = true :=
  kallFrom_single class_10_735

private theorem range_734_736 : kallFrom (boundedSieve 434 1000 14 10) 734 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_734 singleton_735

private theorem range_732_736 : kallFrom (boundedSieve 434 1000 14 10) 732 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_732_734 range_734_736

private theorem range_728_736 : kallFrom (boundedSieve 434 1000 14 10) 728 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_728_732 range_732_736

private theorem range_720_736 : kallFrom (boundedSieve 434 1000 14 10) 720 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_720_728 range_728_736

theorem block_720_736 : kallFrom (boundedSieve 434 1000 14 10) 720 16 = true := range_720_736

end Collatz.Certificate
