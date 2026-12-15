/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P95.Def
public import LeanPool.Dart.Proofs.RingProperties.P83.Def

public import Mathlib.RingTheory.Noetherian.Orzech
public import LeanPool.Dart.Proofs.Injectivity.PInjective

/-! # Database of Ring Theory logic entry 000236 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- A left Noetherian ring is Dedekind finite.

If `a * b = 1` then right multiplication by `b`, `LinearMap.toSpanSingleton R R b : r ↦ r
    * b`,
is a surjective endomorphism of `R` as a left module over itself (`t = (t * a) * b`), hence
injective by Orzech's theorem for Noetherian modules
(`IsNoetherian.injective_of_surjective_endomorphism`).  It sends both `b * a` and `1` to
    `b`, so
`b * a = 1`.

Note this is *not* one-sided information: `IsDedekindFiniteMonoid` is a self-mirror
    condition, so
either side's Noetherian-ness supplies it — which is why `T236` below can normalize DART's
right-Noetherian hypothesis to `P64.left`. -/
theorem isDedekindFiniteMonoid_of_isNoetherianRing [IsNoetherianRing R] :
    IsDedekindFiniteMonoid R := by
  constructor
  intro a b hab
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R R b) := fun t =>
    ⟨t * a, by simp [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, hab]⟩
  have hinj := IsNoetherian.injective_of_surjective_endomorphism
    (LinearMap.toSpanSingleton R R b) hsurj
  refine hinj (a₁ := b * a) (a₂ := 1) ?_
  simp [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, hab]

/-- DART `LOG_000236`: *"ring is Noetherian on the right AND ring is principally
    injective on the
left `===>` ring is co-Hopfian on the left."*

Raw DART: `hyps = ring_deduced("has",3,64) AND ring_deduced("has",2,95)`,
`concs = ring_deduced("has",2,83)` — side code `3` = "on the right" for `PROP_000064`,
    side code
`2` = "on the left" for `PROP_000095` and `PROP_000083`. All three properties follow this
    repo's
left-handed convention, so those side codes transcribe directly as `P64.right R`,
`P95.left R` and `P83.left R`, and the statement below is DART's mixed-sided rule
    verbatim — no
mirroring and no side normalization.

The mathematical content is `DartLean.isUnit_of_leftAnn_eq_bot`: left P-injectivity turns
"`x` has zero left annihilator"
into a one-sided inverse `x * c = 1`, and Dedekind finiteness upgrades it to a unit. Right
Noetherian-ness enters only through Dedekind finiteness, via
`isDedekindFiniteMonoid_of_isNoetherianRing` applied to `Rᵐᵒᵖ` and transported back along
`MulOpposite.isDedekindFiniteMonoid_iff`. (Since `IsDedekindFiniteMonoid` is left-right
symmetric, `P64.left R` would serve equally well; DART's stated side is used here to keep the
transcription literal.)

Both hypotheses are genuinely used: `ℤ` is Noetherian but not P-injective and fails the
conclusion at `x = 2`; von Neumann regular rings such as `End_k(V)` for `dim V` infinite are
(two-sided) P-injective but not Noetherian and fail the conclusion at a shift operator. -/
@[dart_ring_theorem]
theorem T236 : P64.right R ∧ P95.left R → P83.left R := by
  rintro ⟨h64, h95⟩
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have hdf : IsDedekindFiniteMonoid R :=
    MulOpposite.isDedekindFiniteMonoid_iff.mp
      (isDedekindFiniteMonoid_of_isNoetherianRing (R := Rᵐᵒᵖ))
  exact fun _ hx => DartLean.isUnit_of_leftAnn_eq_bot hdf h95 hx

end DartLean
