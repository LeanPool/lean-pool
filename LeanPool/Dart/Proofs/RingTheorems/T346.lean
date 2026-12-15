/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.RingProperties.P125.Def

/-! # Database of Ring Theory logic entry 000346 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000346`: *"ring is Dedekind domain AND ring is commutative AND ring is semiprimitive
`===>` ring is Jacobson AND ring is commutative."*

All four properties are `SymmetricRingProperty`s, so no sidedness is involved. The commutativity
conclusion is immediate from the commutativity hypothesis (and is in fact already implied by
`P111`, which is `commutative_only`).

**Proof of the Jacobson half.** By `isJacobsonRing_iff_prime_eq` it suffices to show
`P.jacobson = P` for every prime `P`. A Dedekind domain has `Ring.DimensionLEOne`, so a *nonzero*
prime is maximal and `Ideal.jacobson_eq_self_of_isMaximal` applies. For `P = ⊥`,
`Ideal.jacobson_bot` turns the goal into `Ring.jacobson R = ⊥`, which is exactly the
semiprimitivity hypothesis `P6`. (`P111` supplies `IsDomain`, so `⊥` really is prime and this is
the only remaining case.)

Note that Noetherianity and integral closedness of the
Dedekind hypothesis are unused — only `IsDomain` + `Ring.DimensionLEOne` + semiprimitivity are
required — so the rule is true for the weaker hypothesis "one-dimensional domain + semiprimitive"
as well. -/
@[dart_ring_theorem]
theorem T346 : P111 R ∧ P1 R ∧ P6 R → P125 R ∧ P1 R := by
  dsimp only [P111, P125, P1, P6, SymmetricRingProperty.coe_apply]
  rintro ⟨⟨hcomm, hdd⟩, -, hjac⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have hdd' : IsDedekindDomain R := hdd
  refine ⟨⟨hcomm, ?_⟩, hcomm⟩
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | hne
  · rw [Ideal.jacobson_bot]
    exact hjac
  · have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne hP
    exact Ideal.jacobson_eq_self_of_isMaximal

end DartLean
