/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.CogeneratorIndecomposable

/-! # Database of Ring Theory logic entry 000247 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000247`: *"ring is cogenerator ring on the right AND ring is strongly connected
`===>` ring is local AND ring is self-injective on the right."*

**Handedness.** `PROP_000102` (cogenerator ring) and `PROP_000080` (self-injective) both carry side
code `3` ("on the right") and both are plain `RingProperty`s, so under this repo's left-handed
mirroring both are `.left`. `PROP_000037` (strongly connected = only trivial idempotents) and
`PROP_000023` (local) have side `0` and are `SymmetricRingProperty`s. Both mirrored occurrences
flip together, so this is DART's rule read at `Rᵐᵒᵖ`.

**Extra hypothesis `[Nontrivial R]` (DART discrepancy).** As literally stated the rule is **false
for the zero ring**: over `R = 0` every module is trivial, so `P102.left R` holds vacuously (its
hypothesis `m ≠ 0` is never met) and `P37 R` holds because `0 = 1`; but `P23 R = IsLocalRing R`
extends `Nontrivial`, so the conclusion fails. Exactly the same zero-ring gap was recorded for
`LOG_000462`/`LOG_000414` in earlier batches. We therefore add `[Nontrivial R]`.

The rule is exactly Lam, *Lectures on Modules and Rings*, GTM 189,
Exercise 19.16A(1), p. 538 — which is precisely what DART's own `CITE_000058` points at, so DART
is right here (modulo the zero ring).

**The proof.**  Both halves live in `DartLean/Slop/QuasiFrobenius/CogeneratorIndecomposable.lean`.

*Self-injective half* (`injective_of_p102_of_trivial_idempotents`).  `R` is nontrivial, so it has
a maximal left ideal `m` and a simple module `U = R ⧸ m`; let `ι : U → E` be an injective hull.
Cogeneration supplies `f : E →ₗ[R] R` with `f (ι u) ≠ 0`; `U` is simple so `ker f ⊓ range ι = ⊥`,
and `range ι` is essential in `E`, so `f` is injective.  Then `range f ≅ E` is an injective
submodule of `R`, hence a direct summand; `P37` makes `R` indecomposable as a left module over
itself, so `range f = ⊤` and `R ≅ E` is injective.  This is Osofsky's cogenerator criterion
(*A generalization of quasi-Frobenius rings*, J. Algebra **4** (1966) 373–387, Lemma 1) plus his
Lemma 2, run inline.

*Local half* (`isLocalRing_of_injective_of_trivial_idempotents`).  Injective + indecomposable
gives **uniform**, so any two nonzero left annihilators `l(a)`, `l(b)` meet; and
`l(a) ⊓ l(b) ≤ l(a+b)`.  If instead `l(a) = 0` then `r ↦ r a` is injective with injective range,
so the range is a summand, hence `⊤`, so `b a = 1` for some `b`; then `a b` is a nonzero
idempotent, so `a b = 1` and `a` is a unit.  As `l(1) = 0`, `{a | l(a) ≠ 0}` is exactly the set
of non-units and is closed under addition — which is `IsLocalRing`.  This route does **not** need
Osofsky's Lemma 4 (idempotents lift modulo `J` for self-injective rings), which is how his own
proof of the local half goes.

**Universes.** `P102.{u} : RingProperty.{u}` quantifies over modules in the ring's own
universe `u`, which is the reading `cogenerates_of_p102` shows is equivalent to DART's
universe-unrestricted wording on every module in every universe.

**Two points.**  (1) *A right cogenerator
ring need not be right self-injective* (this is not Osofsky's theorem).  Osofsky states the
opposite on p. 374 — *"`R_R` may be a cogenerator but not injective (example 2 in Section 2)"* —
and builds that counterexample on pp. 379–380.  (2) `P37` is therefore **not** a convenience used
in the locality half only: it is load-bearing for *both* conjuncts, and it is exactly what rules
Osofsky's Example 2 out (that ring has an infinite orthogonal family of idempotents `eᵢ`). -/
@[dart_ring_theorem]
theorem T247 [Nontrivial R] : P102.{u}.left R ∧ P37 R → P23 R ∧ P80.left R := by
  rintro ⟨hcog, hconn⟩
  have hinj : Module.Injective R R := injective_of_p102_of_trivial_idempotents hcog hconn
  exact ⟨isLocalRing_of_injective_of_trivial_idempotents hinj hconn, hinj⟩

end DartLean
