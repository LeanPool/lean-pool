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

/-! # Database of Ring Theory logic entry 000511 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000511`: "ring is complete local AND ring is analytically normal ===> ring is
normal" (`PROP_000143` ∧ `PROP_000119` ⟹ `PROP_000118`, `variety = 0`, side code `0`).

This is the exact converse of `T510` over the same hypothesis `P143`, and it has the same
one-line proof read backwards: `P143` supplies the isomorphism
`R ≃+* AdicCompletion (maximalIdeal R) R` (`AdicCompletion.ofAlgEquiv`, available because `R` is
`maximalIdeal R`-adically complete), `P119` supplies normality of the target, and
`DartLean.IsNormalRing.of_ringEquiv'` transports it back along the inverse isomorphism.

Both directions being trivial over `P143` is exactly right: for a complete local ring the
completion *is* the ring, so "normal" and "analytically normal" coincide there. The mathematical
content of the analytically-normal circle lives instead in `LOG_000366` (dropping completeness in
favour of quasi-excellence), which is genuinely hard.

All three properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed. -/
@[dart_ring_theorem]
theorem T511 : P143 R ∧ P119 R → P118 R := by
  dsimp [P143, P118, P119]
  rintro ⟨⟨hcomm, hloc, hcomplete⟩, _, _, hnorm⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  have := hcomplete
  refine ⟨hcomm, ?_⟩
  exact DartLean.IsNormalRing.of_ringEquiv'
    (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv.symm hnorm

end DartLean
