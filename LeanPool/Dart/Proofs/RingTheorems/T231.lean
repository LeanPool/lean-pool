/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Injectivity.FaithPage

/-! # Database of Ring Theory logic entry 000231 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000231`: finitely pseudo-Frobenius + nil radical + semiperfect ⟹ self-injective.

DART states the FPF hypothesis and the self-injective conclusion on the right (side code `3`)
and the other two hypotheses two-sidedly (side code `0`, and both `P22` and `P25` are
`SymmetricRingProperty`s here). Following this repo's left-handed convention the
one-sided pair is read on the left: `P79.left R` ("every finitely generated faithful left
`R`-module is a generator") and `P80.left R` (`Module.Injective R R`).

* `P79.left R` unfolds to: `∀ M, Module.Finite R M → FaithfulSMul R M →
  ∃ n (f : (Fin n → M) →ₗ[R] R), Function.Surjective f`.
* `P22 R` is `∀ x ∈ Ring.jacobson R, IsNilpotent x` (nil radical).
* `P25 R` is `P24 R ∧ P25.LiftRad R` (semilocal + idempotents lift modulo the radical),
  i.e. semiperfect.
* `P80.left R` is `Module.Injective R R`.

This is the **Faith–Page structure theorem for semiperfect FPF rings**, assembled from
`DartLean/Slop/Injectivity/FaithPage.lean`:

* `P25` (with `IsArtinianRing.isSemisimpleRing_iff_jacobson`) makes `R ⧸ J(R)` semisimple, and
  together with `P22` this decomposes `1 = ∑ⱼ cⱼ` into orthogonal **local** idempotents
  (`exists_completeOrthogonalIdempotents_isLocalIdempotent`; nilness of `J(R)` supplies the
  idempotent lifting, so `P25`'s lift/rad half is not separately needed).
* Each `R cᵢ` is shown injective (`injective_span_singleton_of_fpf`) by proving that its
  injective hull `E` is already `R cᵢ`: for `y ∈ E` and `U := R cᵢ + R y`, the module
  `U × R g` — where `g` is the sum of those `cⱼ` with `R cⱼ ≇ R cᵢ` — is finitely generated and
  faithful, so `P79` makes it a generator; `R cᵢ` therefore splits off it, and off `R g` it
  cannot (that would give `R cᵢ ≅ R cⱼ` with `R cⱼ ≇ R cᵢ`), so it splits off `U` and Faith–Page
  2.2B (`eq_range_of_split_of_isEssential`, the one place nilness of `J(R)` is spent) forces
  `U = R cᵢ`, whence `y ∈ R cᵢ`.
* `R ≅ ∏ᵢ R cᵢ` (`piEquivOfCompleteOrthogonalIdempotents`) and a finite product of injectives is
  injective, so `Module.Injective R R`.

All three DART hypotheses are used. -/
@[dart_ring_theorem]
theorem T231 : P79.left R ∧ P22 R ∧ P25 R → P80.left R := by
  rintro ⟨hFPF, hnil, hsemiperf⟩
  dsimp [P79, P22, P25, P80] at hFPF hnil hsemiperf ⊢
  -- Semiperfect ⟹ `R ⧸ J(R)` is Artinian and semiprimitive, hence semisimple.
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) := hsemiperf.1
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact FaithPage.injective_self_of_fpf hss hnil hFPF

end DartLean
