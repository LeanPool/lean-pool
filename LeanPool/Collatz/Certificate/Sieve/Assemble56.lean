/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2215

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_896 : kallFrom (boundedSieve 434 1000 14 10) 896 1 = true :=
  kallFrom_single class_10_896

private theorem singleton_897 : kallFrom (boundedSieve 434 1000 14 10) 897 1 = true :=
  kallFrom_single class_10_897

private theorem range_896_898 : kallFrom (boundedSieve 434 1000 14 10) 896 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_896 singleton_897

private theorem singleton_898 : kallFrom (boundedSieve 434 1000 14 10) 898 1 = true :=
  kallFrom_single class_10_898

private theorem singleton_899 : kallFrom (boundedSieve 434 1000 14 10) 899 1 = true :=
  kallFrom_single class_10_899

private theorem range_898_900 : kallFrom (boundedSieve 434 1000 14 10) 898 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_898 singleton_899

private theorem range_896_900 : kallFrom (boundedSieve 434 1000 14 10) 896 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_896_898 range_898_900

private theorem singleton_900 : kallFrom (boundedSieve 434 1000 14 10) 900 1 = true :=
  kallFrom_single class_10_900

private theorem singleton_901 : kallFrom (boundedSieve 434 1000 14 10) 901 1 = true :=
  kallFrom_single class_10_901

private theorem range_900_902 : kallFrom (boundedSieve 434 1000 14 10) 900 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_900 singleton_901

private theorem singleton_902 : kallFrom (boundedSieve 434 1000 14 10) 902 1 = true :=
  kallFrom_single class_10_902

private theorem singleton_903 : kallFrom (boundedSieve 434 1000 14 10) 903 1 = true :=
  kallFrom_single class_10_903

private theorem range_902_904 : kallFrom (boundedSieve 434 1000 14 10) 902 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_902 singleton_903

private theorem range_900_904 : kallFrom (boundedSieve 434 1000 14 10) 900 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_900_902 range_902_904

private theorem range_896_904 : kallFrom (boundedSieve 434 1000 14 10) 896 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_896_900 range_900_904

private theorem singleton_904 : kallFrom (boundedSieve 434 1000 14 10) 904 1 = true :=
  kallFrom_single class_10_904

private theorem singleton_905 : kallFrom (boundedSieve 434 1000 14 10) 905 1 = true :=
  kallFrom_single class_10_905

private theorem range_904_906 : kallFrom (boundedSieve 434 1000 14 10) 904 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_904 singleton_905

private theorem singleton_906 : kallFrom (boundedSieve 434 1000 14 10) 906 1 = true :=
  kallFrom_single class_10_906

private theorem singleton_907 : kallFrom (boundedSieve 434 1000 14 10) 907 1 = true :=
  kallFrom_single class_10_907

private theorem range_906_908 : kallFrom (boundedSieve 434 1000 14 10) 906 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_906 singleton_907

private theorem range_904_908 : kallFrom (boundedSieve 434 1000 14 10) 904 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_904_906 range_906_908

private theorem singleton_908 : kallFrom (boundedSieve 434 1000 14 10) 908 1 = true :=
  kallFrom_single class_10_908

private theorem singleton_909 : kallFrom (boundedSieve 434 1000 14 10) 909 1 = true :=
  kallFrom_single class_10_909

private theorem range_908_910 : kallFrom (boundedSieve 434 1000 14 10) 908 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_908 singleton_909

private theorem singleton_910 : kallFrom (boundedSieve 434 1000 14 10) 910 1 = true :=
  kallFrom_single class_10_910

private theorem singleton_911 : kallFrom (boundedSieve 434 1000 14 10) 911 1 = true :=
  kallFrom_single class_10_911

private theorem range_910_912 : kallFrom (boundedSieve 434 1000 14 10) 910 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_910 singleton_911

private theorem range_908_912 : kallFrom (boundedSieve 434 1000 14 10) 908 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_908_910 range_910_912

private theorem range_904_912 : kallFrom (boundedSieve 434 1000 14 10) 904 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_904_908 range_908_912

private theorem range_896_912 : kallFrom (boundedSieve 434 1000 14 10) 896 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_896_904 range_904_912

theorem block_896_912 : kallFrom (boundedSieve 434 1000 14 10) 896 16 = true := range_896_912

end Collatz.Certificate
