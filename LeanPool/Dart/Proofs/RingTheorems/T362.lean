/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P21.Def
public import LeanPool.Dart.Proofs.RingProperties.P143.Def
public import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-! # Database of Ring Theory logic entry 000362 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000362`: "ring is commutative AND ring is local AND ring is nilpotent radical
===> ring is complete local" (`PROP_000001` ∧ `PROP_000023` ∧ `PROP_000021` ⟹ `PROP_000143`,
`variety = 0`, side code `0` throughout).

`P21` ("nilpotent radical") is `IsNilpotent (Ring.jacobson R)`, and for a local ring
`Ring.jacobson R = IsLocalRing.maximalIdeal R` (`IsLocalRing.ringJacobson_eq_maximalIdeal`).  So
some power of the maximal ideal is `⊥`, the `m`-adic filtration is eventually zero, and `R` is
`m`-adically complete for the cheapest possible reason — the `m`-adic topology is discrete
(`TauCeti.isAdicComplete_of_pow_smul_eq_bot`).  `P143`'s localness component is `P23` verbatim.

All four properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed.  (The `P1` conjunct is redundant in this repo: `P23`, `P21` and `P143`
are all `commutative_only` in DART, so `P143`'s own commutativity witness could equally be taken
from `P143`'s side of the statement — but DART lists it, so it is listed here.) -/
@[dart_ring_theorem]
theorem T362 : P1 R ∧ P23 R ∧ P21 R → P143 R := by
  dsimp [P1, P23, P21, P143]
  rintro ⟨hcomm, hloc, n, hn⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  refine ⟨hcomm, hloc, TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) ?_⟩
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  simpa using congrArg (· • (⊤ : Submodule R R)) hn

end DartLean
