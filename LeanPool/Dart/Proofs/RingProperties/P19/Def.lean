/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.QuasiFrobeniusSymmetry

/-! # Database of Ring Theory property 000019 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000019` ("quasi-Frobenius"): *Noetherian and self-injective*. Formalized as the
conjunction of `P64` (`IsNoetheringRing R`) and `P80` (`Module.Injective R R`), both of which
are already proven invariant under ring isomorphism.

**DART marks this `symmetric = true`.** It is indeed a genuine classical theorem that a one-sided
quasi-Frobenius ring is two-sided quasi-Frobenius (left Noetherian + left self-injective ⟹ right
Noetherian + right self-injective). Its two constituent properties `P64`/`P80` are, individually,
genuinely non-symmetric and are deliberately formalized left-handed in this project (Mathlib's
`IsNoetherianRing`/`Module.Injective R R` are both about the *left* module structure).

The `IsNoetherianRing Rᵐᵒᵖ` half of `symmetric` is fully proved: Faith's theorem
(`P19.isSemiprimaryRing_of_injective`) makes `R` semiprimary, Hopkins–Levitzki
(`P19.isArtinianRing_of_isSemiprimaryRing`) makes it left Artinian, and the double-annihilator
correspondence (`P19.isNoetherianRing_op_of_isArtinianRing`) then yields right Noetherian-ness.
The `Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ` half is proved too (`P19.injective_op_of_kasch`: Baer patching
over the two annihilator conditions), fed by the left Kasch condition
(`P19.exists_ne_zero_forall_mul_eq_zero`), which is the Nakayama permutation of
`DartLean/Slop/Injectivity/NakayamaPermutation.lean`. The whole development is in
`DartLean/Slop/QuasiFrobenius/QuasiFrobeniusSymmetry.lean`. -/
@[dart_property]
def P19 : SymmetricRingProperty where
  toPred R := P64.left R ∧ P80.left R
  well_defined φ h := ⟨P64.well_defined φ h.1, P80.well_defined φ h.2⟩
  symmetric {R} _ h := by
    obtain ⟨hnoeth, hinj⟩ := h
    -- Faith's theorem (`P19.isSemiprimaryRing_of_injective`) + Hopkins–Levitzki: `R` is Artinian.
    have : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth hinj
    have hart : IsArtinianRing R := P19.isArtinianRing_of_isSemiprimaryRing hnoeth
    -- Right Noetherian-ness now follows via the double-annihilator correspondence.
    refine ⟨P19.isNoetherianRing_op_of_isArtinianRing hinj, ?_⟩
    -- Right self-injectivity: Baer patching over the double-annihilator correspondence,
    -- fed by the left Kasch condition (the Nakayama permutation).
    have : IsNoetherianRing R := hnoeth
    exact P19.injective_op_of_kasch hinj (P19.exists_ne_zero_forall_mul_eq_zero hinj)

section

universe v w

/-- `P19` ("quasi-Frobenius") is invariant under `ULift`. Its `toPred` is `P64.left ∧ P80.left`
(Noetherian and self-injective); `P64`/`P80` are handled elsewhere, so this transfers the
two conjuncts directly via the underlying (universe-heterogeneous) Mathlib lemmas
`isNoetherianRing_of_ringEquiv` / `Module.Injective.of_ringEquiv` rather than through
`P64.ulift_iff`/`P80.ulift_iff`. -/
theorem P19.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsNoetherianRing R ∧ Module.Injective R R) :
    IsNoetherianRing S ∧ Module.Injective S S := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨isNoetherianRing_of_ringEquiv R φ, Module.Injective.of_ringEquiv φ φ.toSemilinearEquiv⟩

theorem P19.ulift_iff : RingPropertyULifts.{v, w} P19 P19 := fun {R : Type v} [Ring R] =>
  ⟨P19.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P19.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
