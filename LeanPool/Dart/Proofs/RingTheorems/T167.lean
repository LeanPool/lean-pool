/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P43.Def
public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingTheorems.T301

public import Mathlib.RingTheory.LittleWedderburn

/-! # Database of Ring Theory logic entry 000167 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Domain ∧ finite ⟹ commutative ∧ division ring: Wedderburn's little theorem
(`Finite.isDomain_to_isField`, `Mathlib.RingTheory.LittleWedderburn`) gives `IsField R`, which is
exactly `P54 R`; `T301` already splits that into `P1 R ∧ P2 R`. -/
@[dart_ring_theorem]
theorem T167 : P8 R ∧ P43 R → P1 R ∧ P2 R := by
  dsimp [P8, P43, P1, P2]
  rintro ⟨hdom, hfin⟩
  exact T301.mp (Finite.isDomain_to_isField R)

end DartLean
