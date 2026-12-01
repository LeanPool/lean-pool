/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2012

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_800 : kallFrom (boundedSieve 434 1000 14 10) 800 1 = true :=
  kallFrom_single class_10_800

private theorem singleton_801 : kallFrom (boundedSieve 434 1000 14 10) 801 1 = true :=
  kallFrom_single class_10_801

private theorem range_800_802 : kallFrom (boundedSieve 434 1000 14 10) 800 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_800 singleton_801

private theorem singleton_802 : kallFrom (boundedSieve 434 1000 14 10) 802 1 = true :=
  kallFrom_single class_10_802

private theorem singleton_803 : kallFrom (boundedSieve 434 1000 14 10) 803 1 = true :=
  kallFrom_single class_10_803

private theorem range_802_804 : kallFrom (boundedSieve 434 1000 14 10) 802 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_802 singleton_803

private theorem range_800_804 : kallFrom (boundedSieve 434 1000 14 10) 800 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_800_802 range_802_804

private theorem singleton_804 : kallFrom (boundedSieve 434 1000 14 10) 804 1 = true :=
  kallFrom_single class_10_804

private theorem singleton_805 : kallFrom (boundedSieve 434 1000 14 10) 805 1 = true :=
  kallFrom_single class_10_805

private theorem range_804_806 : kallFrom (boundedSieve 434 1000 14 10) 804 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_804 singleton_805

private theorem singleton_806 : kallFrom (boundedSieve 434 1000 14 10) 806 1 = true :=
  kallFrom_single class_10_806

private theorem singleton_807 : kallFrom (boundedSieve 434 1000 14 10) 807 1 = true :=
  kallFrom_single class_10_807

private theorem range_806_808 : kallFrom (boundedSieve 434 1000 14 10) 806 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_806 singleton_807

private theorem range_804_808 : kallFrom (boundedSieve 434 1000 14 10) 804 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_804_806 range_806_808

private theorem range_800_808 : kallFrom (boundedSieve 434 1000 14 10) 800 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_800_804 range_804_808

private theorem singleton_808 : kallFrom (boundedSieve 434 1000 14 10) 808 1 = true :=
  kallFrom_single class_10_808

private theorem singleton_809 : kallFrom (boundedSieve 434 1000 14 10) 809 1 = true :=
  kallFrom_single class_10_809

private theorem range_808_810 : kallFrom (boundedSieve 434 1000 14 10) 808 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_808 singleton_809

private theorem singleton_810 : kallFrom (boundedSieve 434 1000 14 10) 810 1 = true :=
  kallFrom_single class_10_810

private theorem singleton_811 : kallFrom (boundedSieve 434 1000 14 10) 811 1 = true :=
  kallFrom_single class_10_811

private theorem range_810_812 : kallFrom (boundedSieve 434 1000 14 10) 810 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_810 singleton_811

private theorem range_808_812 : kallFrom (boundedSieve 434 1000 14 10) 808 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_808_810 range_810_812

private theorem singleton_812 : kallFrom (boundedSieve 434 1000 14 10) 812 1 = true :=
  kallFrom_single class_10_812

private theorem singleton_813 : kallFrom (boundedSieve 434 1000 14 10) 813 1 = true :=
  kallFrom_single class_10_813

private theorem range_812_814 : kallFrom (boundedSieve 434 1000 14 10) 812 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_812 singleton_813

private theorem singleton_814 : kallFrom (boundedSieve 434 1000 14 10) 814 1 = true :=
  kallFrom_single class_10_814

private theorem singleton_815 : kallFrom (boundedSieve 434 1000 14 10) 815 1 = true :=
  kallFrom_single class_10_815

private theorem range_814_816 : kallFrom (boundedSieve 434 1000 14 10) 814 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_814 singleton_815

private theorem range_812_816 : kallFrom (boundedSieve 434 1000 14 10) 812 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_812_814 range_814_816

private theorem range_808_816 : kallFrom (boundedSieve 434 1000 14 10) 808 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_808_812 range_812_816

private theorem range_800_816 : kallFrom (boundedSieve 434 1000 14 10) 800 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_800_808 range_808_816

theorem block_800_816 : kallFrom (boundedSieve 434 1000 14 10) 800 16 = true := range_800_816

end Collatz.Certificate
