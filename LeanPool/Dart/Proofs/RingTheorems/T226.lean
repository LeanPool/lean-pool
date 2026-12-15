/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.Proofs.Distributive.Distributive
public import LeanPool.Dart.Proofs.Distributive.DistributiveCorner

/-! # Database of Ring Theory logic entry 000226 -/

@[expose] public section

universe u

namespace DartLean

namespace T226Aux

variable {R : Type u} [Ring R]

/-- The *semilocal* content of `P82` on either side, transported to `R` itself.

`P82.left R` is by definition `IsArtinianRing (R ⧸ J(R)) ∧ (J(R) left T-nilpotent)`, so its first
conjunct is literally `P24 R`. `P82.right R` is the same statement at `Rᵐᵒᵖ`, whose first
conjunct is `P24 Rᵐᵒᵖ`; since `P24` is a genuine `SymmetricRingProperty` (semilocality is
left-right symmetric, see `DartLean/RingProperties/P24/Def.lean`) that comes back to `R`. -/
theorem T226_semilocal_of_perfect (hperf : P82.left R ∨ P82.right R) :
    IsArtinianRing (R ⧸ Ring.jacobson R) := by
  rcases hperf with h | h
  · exact h.1
  · exact (P24.symmetric_iff R).mpr h.1

/-- Half of the conclusion, and the half that is *not* a gap: a semilocal ring has semisimple
Jacobson quotient. `R ⧸ J(R)` is Artinian by `T226_semilocal_of_perfect` and semiprimitive by
`Ring.jacobson_quotient_jacobson`, and Artinian + semiprimitive is semisimple
(`IsArtinianRing.isSemisimpleRing_iff_jacobson`). Distributivity is not needed here. -/
theorem T226_isSemisimpleRing_of_perfect (hperf : P82.left R ∨ P82.right R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := T226_semilocal_of_perfect hperf
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)

/-- **The same-sided half of `LOG_000226`**: a ring whose lattice of left ideals is distributive
and which is *left* perfect has nilpotent Jacobson radical.

This is the whole mathematical content of the rule on the same-sided branches. Distributivity makes
`J ⧸ J²` a squarefree semisimple `R ⧸ J`-module, hence of finite length, so `J` is finitely
generated (Nakayama for T-nilpotent radicals lifts a generating set of `J ⧸ J²`); and a finitely
generated left T-nilpotent two-sided ideal is nilpotent by König's lemma applied to the finitely
branching tree of nonzero words in a finite generating set. See
    `DartLean/Slop/Distributive/Distributive.lean`.
-/
theorem T226_isNilpotent_jacobson_left (hdist : P104.left R) (hperf : P82.left R) :
    IsNilpotent (Ring.jacobson R) :=
  isNilpotent_jacobson_of_distrib_of_isLeftTNilpotent hdist
    (T226_isSemisimpleRing_of_perfect (Or.inl hperf)) hperf.2

/-- **`LOG_000226`, the nilpotency half, in all four side combinations.**

`P82` gives a semisimple `R ⧸ J(R)` (`T226_isSemisimpleRing_of_perfect`) and T-nilpotence of
`J(R)` on one side or the other; `P104` gives distributivity of the lattice of left ideals of `R`
or of `Rᵐᵒᵖ`. `DartLean.isNilpotent_jacobson_of_distrib` needs the distributivity and the
semisimple quotient of the *same* ring but accepts T-nilpotence on **either** side, so the two
left-distributive branches are handled in `R` and the two right-distributive ones in `Rᵐᵒᵖ`
(transporting nilpotence back with `TauCeti.Ring.isNilpotent_jacobson_mulOpposite_iff`).

The mixed branches — which DART's side code `4` on both hypotheses does assert, and which the
classical same-sided statement does not cover — are therefore *proved*, not assumed: the corner
argument never needs Nakayama on the distributive side. -/
theorem T226_isNilpotent_jacobson (hdist : P104.left R ∨ P104.right R)
    (hperf : P82.left R ∨ P82.right R) : IsNilpotent (Ring.jacobson R) := by
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := T226_isSemisimpleRing_of_perfect hperf
  rcases hdist with hd | hd
  · refine isNilpotent_jacobson_of_distrib hd hss ?_
    rcases hperf with hp | hp
    · exact Or.inl hp.2
    · exact Or.inr (isRightTNilpotent_jacobson_of_op R hp.2)
  · refine (_root_.TauCeti.Ring.isNilpotent_jacobson_mulOpposite_iff R).mp ?_
    have hssop : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
      (_root_.TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mpr hss
    refine isNilpotent_jacobson_of_distrib hd hssop ?_
    rcases hperf with hp | hp
    · exact Or.inr (isRightTNilpotent_jacobson_mulOpposite R hp.2)
    · exact Or.inl hp.2

end T226Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000226`: *"ring is distributive on the left or right AND ring is perfect on the left
or right ===> ring is semiprimary."*

Sidedness in the raw rule: both hypotheses carry side code `4` ("on the left **or** right"), i.e.
genuine disjunctions, and the conclusion `PROP_000020` (semiprimary) carries side code `0` because
it is `symmetric: true` (`P20 : SymmetricRingProperty`, `IsSemiprimaryRing`). Both hypothesis
properties are `symmetric: false` in DART — `P104` (the ideal lattice is distributive) and `P82`
(Bass-perfect) are honestly one-sided — so per this repo's left-handed convention they are spelled
`P.left R ∨ P.right R`, with `P.right R` unfolding to `P.toPred Rᵐᵒᵖ`.

Note that the side-`4` encoding makes DART assert all *four* side combinations, including the two
mixed ones (left distributive + right perfect, and vice versa). The classical statement in the
literature (Tuganbaev, *Semidistributive Modules and Rings*, p. 156 — DART's `CITE_000052`) is the
same-sided one, but the mixed cases are **proved here as well**, so DART's encoding is accurate:
the argument used (below) consumes distributivity only through the corner rings `eᵢ R eᵢ`, and
T-nilpotence only through Nakayama *inside a corner* and through nilpotence of a single element,
both of which work on either side.

The proof splits the conclusion into its two `IsSemiprimaryRing` fields:

* semisimplicity of `R ⧸ J(R)` follows from the *perfect* hypothesis alone (semilocal ⟹ Artinian
  Jacobson quotient, which is semiprimitive, hence semisimple) —
    `T226_isSemisimpleRing_of_perfect`;
* nilpotence of `J(R)` is the real content, `T226Aux.T226_isNilpotent_jacobson`: `1` splits into
  finitely many local idempotents `eᵢ` (idempotents lift along the nil radical of a ring with
  semisimple Jacobson quotient), a local corner of a *distributive* ring is a chain ring
  (Stephenson's criterion), so each `eᵢ J eᵢ` is principal and hence nilpotent, and
  `J² = ⨆ᵢ J eᵢ J` is a finite join of nilpotent two-sided ideals. See
  `DartLean/Slop/Distributive/DistributiveCorner.lean`; the same-sided case also has a second,
    independent proof
  through finite generation of `J` in `DartLean/Slop/Distributive/Distributive.lean`
  (`T226Aux.T226_isNilpotent_jacobson_left`).
-/
@[dart_ring_theorem]
theorem T226 : (P104.left R ∨ P104.right R) ∧ (P82.left R ∨ P82.right R) → P20 R := by
  rintro ⟨hdist, hperf⟩
  change IsSemiprimaryRing R
  exact
    { isSemisimpleRing := T226Aux.T226_isSemisimpleRing_of_perfect hperf
      isNilpotent := T226Aux.T226_isNilpotent_jacobson hdist hperf }

end DartLean
