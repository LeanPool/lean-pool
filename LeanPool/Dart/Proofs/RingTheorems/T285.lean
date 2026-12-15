/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P127.Def
public import LeanPool.Dart.Proofs.RingProperties.P130.Def

/-! # Database of Ring Theory logic entry 000285 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000285`: "ring is Krull domain ===> ring is normal domain".

`P130` (Krull domain, `DartLean/Slop/RingProperties/P130/Def.lean`) is DART's three conditions on
a commutative domain `R`: (1) the localization at every height-one prime is a DVR, (2) `R` is the
intersection of those localizations inside `Frac R`, (3) every nonzero element lies in only
finitely many height-one primes. `P127` (normal domain) is `IsDomain R ∧ IsIntegrallyClosed R`.
Both are `commutative_only` and symmetric, so no sidedness is involved.

Proof: domainhood is carried over verbatim, and only conditions (1) and (2) are needed for
integral closedness. Let `x : Frac R` be integral over `R`. For each height-one prime `P`, the
localization `R_P` is a DVR by (1), hence a UFD, hence integrally closed
(`UniqueFactorizationMonoid.instIsIntegrallyClosed`); `Frac R` is also the fraction field of `R_P`
(Mathlib's `IsFractionRing (Localization.AtPrime P) (FractionRing R)` instance for domains), and
`x` is integral over `R_P` by base change up the tower `R → R_P → Frac R`. So `x` lies in the image
of `R_P`, i.e. `x = a / s` with `s ∉ P` — exactly the hypothesis of (2), which then places `x` in
`R`. Condition (3) is unused. -/
@[dart_ring_theorem]
theorem T285 : P130 R → P127 R := by
  dsimp [P130, P127]
  rintro ⟨hcomm, hdom, hdvr, hint, hfin⟩
  refine ⟨hcomm, hdom, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  apply hint x
  intro P hP hht
  have : P.IsPrime := hP
  have : IsDiscreteValuationRing (Localization.AtPrime P) := hdvr P hP hht
  have hxint : IsIntegral (Localization.AtPrime P) x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxint
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl y
  refine ⟨a, s, s.property, ?_⟩
  have hcon := congrArg (algebraMap (Localization.AtPrime P) (FractionRing R)) hs
  rw [map_mul, hy, ← IsScalarTower.algebraMap_apply R _ (FractionRing R),
    ← IsScalarTower.algebraMap_apply R _ (FractionRing R)] at hcon
  exact hcon

end DartLean
