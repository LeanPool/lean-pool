/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2299

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_960 : kallFrom (boundedSieve 434 1000 14 10) 960 1 = true :=
  kallFrom_single class_10_960

private theorem singleton_961 : kallFrom (boundedSieve 434 1000 14 10) 961 1 = true :=
  kallFrom_single class_10_961

private theorem range_960_962 : kallFrom (boundedSieve 434 1000 14 10) 960 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_960 singleton_961

private theorem singleton_962 : kallFrom (boundedSieve 434 1000 14 10) 962 1 = true :=
  kallFrom_single class_10_962

private theorem singleton_963 : kallFrom (boundedSieve 434 1000 14 10) 963 1 = true :=
  kallFrom_single class_10_963

private theorem range_962_964 : kallFrom (boundedSieve 434 1000 14 10) 962 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_962 singleton_963

private theorem range_960_964 : kallFrom (boundedSieve 434 1000 14 10) 960 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_960_962 range_962_964

private theorem singleton_964 : kallFrom (boundedSieve 434 1000 14 10) 964 1 = true :=
  kallFrom_single class_10_964

private theorem singleton_965 : kallFrom (boundedSieve 434 1000 14 10) 965 1 = true :=
  kallFrom_single class_10_965

private theorem range_964_966 : kallFrom (boundedSieve 434 1000 14 10) 964 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_964 singleton_965

private theorem singleton_966 : kallFrom (boundedSieve 434 1000 14 10) 966 1 = true :=
  kallFrom_single class_10_966

private theorem singleton_967 : kallFrom (boundedSieve 434 1000 14 10) 967 1 = true :=
  kallFrom_single class_10_967

private theorem range_966_968 : kallFrom (boundedSieve 434 1000 14 10) 966 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_966 singleton_967

private theorem range_964_968 : kallFrom (boundedSieve 434 1000 14 10) 964 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_964_966 range_966_968

private theorem range_960_968 : kallFrom (boundedSieve 434 1000 14 10) 960 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_960_964 range_964_968

private theorem singleton_968 : kallFrom (boundedSieve 434 1000 14 10) 968 1 = true :=
  kallFrom_single class_10_968

private theorem singleton_969 : kallFrom (boundedSieve 434 1000 14 10) 969 1 = true :=
  kallFrom_single class_10_969

private theorem range_968_970 : kallFrom (boundedSieve 434 1000 14 10) 968 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_968 singleton_969

private theorem singleton_970 : kallFrom (boundedSieve 434 1000 14 10) 970 1 = true :=
  kallFrom_single class_10_970

private theorem singleton_971 : kallFrom (boundedSieve 434 1000 14 10) 971 1 = true :=
  kallFrom_single class_10_971

private theorem range_970_972 : kallFrom (boundedSieve 434 1000 14 10) 970 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_970 singleton_971

private theorem range_968_972 : kallFrom (boundedSieve 434 1000 14 10) 968 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_968_970 range_970_972

private theorem singleton_972 : kallFrom (boundedSieve 434 1000 14 10) 972 1 = true :=
  kallFrom_single class_10_972

private theorem singleton_973 : kallFrom (boundedSieve 434 1000 14 10) 973 1 = true :=
  kallFrom_single class_10_973

private theorem range_972_974 : kallFrom (boundedSieve 434 1000 14 10) 972 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_972 singleton_973

private theorem singleton_974 : kallFrom (boundedSieve 434 1000 14 10) 974 1 = true :=
  kallFrom_single class_10_974

private theorem singleton_975 : kallFrom (boundedSieve 434 1000 14 10) 975 1 = true :=
  kallFrom_single class_10_975

private theorem range_974_976 : kallFrom (boundedSieve 434 1000 14 10) 974 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_974 singleton_975

private theorem range_972_976 : kallFrom (boundedSieve 434 1000 14 10) 972 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_972_974 range_974_976

private theorem range_968_976 : kallFrom (boundedSieve 434 1000 14 10) 968 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_968_972 range_972_976

private theorem range_960_976 : kallFrom (boundedSieve 434 1000 14 10) 960 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_960_968 range_968_976

theorem block_960_976 : kallFrom (boundedSieve 434 1000 14 10) 960 16 = true := range_960_976

end Collatz.Certificate
