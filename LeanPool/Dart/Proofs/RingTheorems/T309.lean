/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P118.Def
public import LeanPool.Dart.RingProperties.P10.Def

public import Mathlib.RingTheory.LocalProperties.Reduced

/-! # Database of Ring Theory logic entry 000309 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000309`: "ring is normal ===> ring is reduced".

`P118` ("normal") is the genuine *local* condition of Stacks
[037B](https://stacks.math.columbia.edu/tag/037B): `R` is commutative and `Localization.AtPrime p`
is an integrally closed **domain** for every prime `p`. It is emphatically *not*
`IsDomain R ∧ IsIntegrallyClosed R` — a normal ring need not be a domain (`ℤ × ℤ`, `𝔽₂ × 𝔽₂`) —
so this implication is real content and not a projection out of a bundled conjunction.

Proof: reducedness is a local property. Each `Localization.AtPrime m` at a *maximal* `m` is a
domain by hypothesis (maximal ideals are prime), hence reduced, and
    `isReduced_ofLocalizationMaximal`
lifts that back to `R`. Concretely this is the injectivity of `R → ∏_m R_m`: a nilpotent `x` dies
in every `R_m` because each `R_m` is a domain, so `x = 0`.

Only the `IsDomain` half of `P118`'s local conjunction is used; integral closedness of the
localizations is irrelevant to reducedness. Both properties are symmetric
(`SymmetricRingProperty`), so no handedness question arises. -/
@[dart_ring_theorem]
theorem T309 : P118 R → P10 R := by
  dsimp [P118, P10]
  rintro ⟨hcomm, h⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine isReduced_ofLocalizationMaximal R ?_
  intro J hJ
  have : J.IsPrime := hJ.isPrime
  have : IsDomain (Localization.AtPrime J) := (h J).1
  infer_instance

end DartLean
