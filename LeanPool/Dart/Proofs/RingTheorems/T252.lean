/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.Radicals.LocalRingBasic

/-! # Database of Ring Theory logic entry 000252 -/

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

variable {R : Type u} [Ring R]

/-- DART `LOG_000252`: *"ring is local AND ring is nonzero socle on the right `===>` ring is Kasch
on the right."*

**Handedness.** `PROP_000023` (local) has side code `0` and `P23` is a `SymmetricRingProperty`, so
it is spelled `P23 R`. `PROP_000100` (nonzero socle) and `PROP_000081` (Kasch) both carry side code
`3` ("on the right"), which is this repo's `.right` directly (`.right := toPred Rᵐᵒᵖ`; see the
corrected note in `T417`'s docstring), i.e. "nonzero *right* socle ⟹ *right* Kasch". `T252` below
is the left-handed core `T252_mirror` instantiated at `Rᵐᵒᵖ`.

**Proof.** Over a local ring there is, up to isomorphism, only one simple left module. Concretely
(`DartLean/Slop/Radicals/LocalRingBasic.lean`): the nonunits of a local ring form a proper left
    ideal
`nonunitsIdeal R`, and *every* maximal left ideal equals it
(`IsLocalRing.eq_nonunitsIdeal_of_isMaximal`). By `isSimpleModule_iff_quot_maximal` every simple
left module is `R ⧸ J` for some maximal left ideal `J`, hence is `R ⧸ nonunitsIdeal R`.

A nonzero socle supplies a minimal left ideal: `socle R = sSup {p : Ideal R | IsSimpleModule R p}`,
so if no left ideal were simple the supremum would be `sSup ∅ = ⊥`. That minimal left ideal `I` is
itself a simple left module, so `↥I ≃ₗ R ⧸ nonunitsIdeal R ≃ₗ M` for any simple `M`, which is
exactly the Kasch condition.

The zero ring is excluded automatically since
Mathlib's `IsLocalRing` extends `Nontrivial`. -/
theorem T252_mirror : P23 R ∧ P100.left R → P81.left R := by
  dsimp [P23, P81, P100, RingProperty.left]
  rintro ⟨hloc, hsoc⟩ M _ _ hM
  have _ : IsLocalRing R := hloc
  -- A nonzero socle gives a minimal left ideal.
  obtain ⟨I, hI⟩ : ∃ I : Ideal R, IsSimpleModule R I := by
    by_contra hc
    push Not at hc
    refine hsoc ?_
    have hempty : {p : Ideal R | IsSimpleModule R p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp => hc p hp
    rw [Ring.socle_def, hempty, sSup_empty]
  refine ⟨I, hI, ?_⟩
  -- Both `M` and `↥I` are `R ⧸ (the unique maximal left ideal)`.
  obtain ⟨J, hJmax, ⟨eM⟩⟩ := isSimpleModule_iff_quot_maximal.mp hM
  obtain ⟨K, hKmax, ⟨eI⟩⟩ := isSimpleModule_iff_quot_maximal.mp hI
  have hJK : J = K :=
    (eq_nonunitsIdeal_of_isMaximal hJmax).trans (eq_nonunitsIdeal_of_isMaximal hKmax).symm
  subst hJK
  exact ⟨eM.trans eI.symm⟩

@[dart_ring_theorem]
theorem T252 : P23 R ∧ P100.right R → P81.right R := fun ⟨hloc, hsoc⟩ =>
  T252_mirror (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P23).mp hloc, hsoc⟩

end DartLean
