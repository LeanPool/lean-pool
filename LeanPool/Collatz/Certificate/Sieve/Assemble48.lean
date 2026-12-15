/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1916

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_768 : kallFrom (boundedSieve 434 1000 14 10) 768 1 = true :=
  kallFrom_single class_10_768

private theorem singleton_769 : kallFrom (boundedSieve 434 1000 14 10) 769 1 = true :=
  kallFrom_single class_10_769

private theorem range_768_770 : kallFrom (boundedSieve 434 1000 14 10) 768 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_768 singleton_769

private theorem singleton_770 : kallFrom (boundedSieve 434 1000 14 10) 770 1 = true :=
  kallFrom_single class_10_770

private theorem singleton_771 : kallFrom (boundedSieve 434 1000 14 10) 771 1 = true :=
  kallFrom_single class_10_771

private theorem range_770_772 : kallFrom (boundedSieve 434 1000 14 10) 770 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_770 singleton_771

private theorem range_768_772 : kallFrom (boundedSieve 434 1000 14 10) 768 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_768_770 range_770_772

private theorem singleton_772 : kallFrom (boundedSieve 434 1000 14 10) 772 1 = true :=
  kallFrom_single class_10_772

private theorem singleton_773 : kallFrom (boundedSieve 434 1000 14 10) 773 1 = true :=
  kallFrom_single class_10_773

private theorem range_772_774 : kallFrom (boundedSieve 434 1000 14 10) 772 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_772 singleton_773

private theorem singleton_774 : kallFrom (boundedSieve 434 1000 14 10) 774 1 = true :=
  kallFrom_single class_10_774

private theorem singleton_775 : kallFrom (boundedSieve 434 1000 14 10) 775 1 = true :=
  kallFrom_single class_10_775

private theorem range_774_776 : kallFrom (boundedSieve 434 1000 14 10) 774 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_774 singleton_775

private theorem range_772_776 : kallFrom (boundedSieve 434 1000 14 10) 772 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_772_774 range_774_776

private theorem range_768_776 : kallFrom (boundedSieve 434 1000 14 10) 768 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_768_772 range_772_776

private theorem singleton_776 : kallFrom (boundedSieve 434 1000 14 10) 776 1 = true :=
  kallFrom_single class_10_776

private theorem singleton_777 : kallFrom (boundedSieve 434 1000 14 10) 777 1 = true :=
  kallFrom_single class_10_777

private theorem range_776_778 : kallFrom (boundedSieve 434 1000 14 10) 776 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_776 singleton_777

private theorem singleton_778 : kallFrom (boundedSieve 434 1000 14 10) 778 1 = true :=
  kallFrom_single class_10_778

private theorem singleton_779 : kallFrom (boundedSieve 434 1000 14 10) 779 1 = true :=
  kallFrom_single class_10_779

private theorem range_778_780 : kallFrom (boundedSieve 434 1000 14 10) 778 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_778 singleton_779

private theorem range_776_780 : kallFrom (boundedSieve 434 1000 14 10) 776 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_776_778 range_778_780

private theorem singleton_780 : kallFrom (boundedSieve 434 1000 14 10) 780 1 = true :=
  kallFrom_single class_10_780

private theorem singleton_781 : kallFrom (boundedSieve 434 1000 14 10) 781 1 = true :=
  kallFrom_single class_10_781

private theorem range_780_782 : kallFrom (boundedSieve 434 1000 14 10) 780 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_780 singleton_781

private theorem singleton_782 : kallFrom (boundedSieve 434 1000 14 10) 782 1 = true :=
  kallFrom_single class_10_782

private theorem singleton_783 : kallFrom (boundedSieve 434 1000 14 10) 783 1 = true :=
  kallFrom_single class_10_783

private theorem range_782_784 : kallFrom (boundedSieve 434 1000 14 10) 782 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_782 singleton_783

private theorem range_780_784 : kallFrom (boundedSieve 434 1000 14 10) 780 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_780_782 range_782_784

private theorem range_776_784 : kallFrom (boundedSieve 434 1000 14 10) 776 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_776_780 range_780_784

private theorem range_768_784 : kallFrom (boundedSieve 434 1000 14 10) 768 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_768_776 range_776_784

theorem block_768_784 : kallFrom (boundedSieve 434 1000 14 10) 768 16 = true := range_768_784

end Collatz.Certificate
