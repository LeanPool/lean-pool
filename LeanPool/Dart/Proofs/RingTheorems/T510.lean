/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P118.Def
public import LeanPool.Dart.Proofs.RingProperties.P119.Def
public import LeanPool.Dart.Proofs.RingProperties.P143.Def

/-! # Database of Ring Theory logic entry 000510 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000510`: "ring is complete local AND ring is normal ===> ring is
  analytically
normal" (`PROP_000143` ∧ `PROP_000118` ⟹ `PROP_000119`, `variety = 0`, side code `0`).

All three properties are `SymmetricRingProperty.ofCommRingProperty`s, so no sidedness is
involved.

The proof is the trivial one: `P143` says `R` is local and `IsAdicComplete (maximalIdeal
  R) R`,
so `AdicCompletion.ofAlgEquiv` makes `R ≃+* AdicCompletion (maximalIdeal R) R`; `P118`
  says `R`
is a normal ring in the Stacks sense (every localization at a prime is an integrally closed
domain), which is exactly `IsNormalRing R` as defined for `P119`, and normality
  transports along
that isomorphism by `DartLean.IsNormalRing.of_ringEquiv'`.

Neither `P119` nor this proof needs a Noetherian hypothesis: `P119` is DART's literal
  reading ("a local ring whose completion
is a normal ring"), and here the completion *is* `R`. -/
@[dart_ring_theorem]
theorem T510 : P143 R ∧ P118 R → P119 R := by
  dsimp [P143, P118, P119]
  rintro ⟨⟨hcomm, hloc, hcomplete⟩, _, hnorm⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  have := hcomplete
  refine ⟨hcomm, hloc, ?_⟩
  exact DartLean.IsNormalRing.of_ringEquiv'
    (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv hnorm

end DartLean
