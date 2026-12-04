/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P112.Def
public import LeanPool.Dart.RingProperties.P127.Def
public import LeanPool.Dart.Proofs.Valuation.Prufer
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! # Database of Ring Theory logic entry 000314 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The mathematical content of DART `LOG_000314`: a domain all of whose finitely generated
ideals are projective (a Prüfer domain) is integrally closed.

Rather than running the classical dual-basis/invertible-ideal argument globally, the proof
localizes. `IsIntegrallyClosed` is a local property
(`IsIntegrallyClosed.of_localization_maximal`), so it suffices to treat `Localization.AtPrime P`
for `P` maximal. There `valuationRing_localization_atPrime` (this repo's
    `DartLean/Slop/Valuation/Prufer.lean`,
which builds the dual-basis machinery) says the localization is a valuation ring;
a valuation ring is Bézout, hence a GCD domain, hence integrally closed
(`GCDMonoid.toIsIntegrallyClosed`). -/
theorem isIntegrallyClosed_of_fg_projective {R : Type*} [CommRing R] [IsDomain R]
    (h : ∀ I : Ideal R, I.FG → Module.Projective R I) : IsIntegrallyClosed R := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ _
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : ValuationRing (Localization.AtPrime P) := valuationRing_localization_atPrime h P
  exact GCDMonoid.toIsIntegrallyClosed

/-- DART `LOG_000314`: "ring is Prüfer domain ===> ring is normal domain".

`P112` (Prüfer domain) is `IsDomain R ∧ (∀ I : Ideal R, I.FG → Module.Projective R I)` wrapped
by `SymmetricRingProperty.ofCommRingProperty`; `P127` (normal domain) is
`IsDomain R ∧ IsIntegrallyClosed R` under the same wrapper. So the commutativity witness and the
`IsDomain` half transport verbatim, and the entire content of the rule is the second half:
a Prüfer domain is integrally closed. That is delegated to
`isIntegrallyClosed_of_fg_projective`.

Handedness: both properties are `SymmetricRingProperty` built from `.ofCommRingProperty`, and
DART marks both `commutative_only`, so no left/right choice arises.

`IsDomain` already carries `Nontrivial`, so the zero ring is excluded on both sides. The rule is
    *not* definitional — the
`IsDomain` conjunct is shared boilerplate, but "integrally closed" is genuine content. -/
@[dart_ring_theorem]
theorem T314 : P112 R → P127 R := by
  dsimp [P112, P127]
  rintro ⟨hcomm, hdom, hproj⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hdom
  exact ⟨hcomm, hdom, isIntegrallyClosed_of_fg_projective hproj⟩

end DartLean
