/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.Proofs.RingProperties.P97.Def

/-! # Database of Ring Theory property 000082 -/

@[expose] public section

namespace DartLean

/-- DART `PROP_000082` ("perfect", Bass's notion of a perfect ring).

DART's definition: *"`R` is semilocal and `J(R)` is right T-nilpotent."*

This is literally the conjunction of DART's `PROP_000024` ("semilocal", `P24`, i.e.
`IsArtinianRing (R ⧸ Ring.jacobson R)`) and `PROP_000097` ("T-nilpotent radical", `P97`), so both
conjuncts are already fully formalized and `well_defined` is obtained by destructuring the
conjunction and applying the corresponding field of `P24`/`P97` to each half.

Per this repo's left-handed convention, **both** conjuncts are the left-handed versions: the
semilocal half uses Mathlib's `Ring.jacobson` (intersection of the maximal *left* ideals, though it
is in fact left-right symmetric — see `TauCeti.Ring.op_mem_jacobson_mulOpposite_iff`), and the
T-nilpotence half is *left* T-nilpotence of
`J(R)` as spelled in `P97` (products taken in index order `f 0 * f 1 * ⋯ * f n`), not DART's stated
"right". So `P82.left` is "left perfect" and `P82.right` is "right perfect".

DART marks `PROP_000082` `symmetric: false`, so this is a plain `RingProperty` and consumers must
go through `P82.left` / `P82.right`. That asymmetry is genuine and is inherited entirely from the
`P97` conjunct: the semilocal half `P24` *is* symmetric, but left and right T-nilpotence of `J(R)`
differ, which is exactly the classical left-perfect/right-perfect dichotomy in Bass's theorem.

Note that Mathlib's
`PerfectRing` (`Mathlib/RingTheory/Perfection.lean`) is the unrelated characteristic-`p`
Frobenius-bijective notion, a pure name collision. -/
@[dart_property]
def P82 : RingProperty where
  toPred R := IsArtinianRing (R ⧸ Ring.jacobson R) ∧
    (∀ f : ℕ → R, (∀ i, f i ∈ Ring.jacobson R) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0)
  well_defined φ h := ⟨P24.well_defined φ h.1, P97.well_defined φ h.2⟩

section

universe v w

/-- `P82` (left perfect) is invariant under `ULift`. -/
theorem P82.ulift_iff : RingPropertyULifts.{v, w} P82 P82 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P24.ulift_iff.mp h1, P97.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P24.ulift_iff.mpr h1, P97.ulift_iff.mpr h2⟩

end

end DartLean
