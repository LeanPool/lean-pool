/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.Injectivity.BabaOshiro

/-! # Database of Ring Theory logic entry 000463 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000463`: *"ring is semiprimary AND ring is simple-injective on the right `===>`
ring is self-injective on the right."*

**Handedness.** `PROP_000020` (semiprimary) has side `0` and `P20` is a `SymmetricRingProperty`,
so it appears as `P20 R`.  `PROP_000107` (simple-injective) and `PROP_000080` (self-injective)
both carry side `3`; every sided occurrence in the rule is on the *same* side, so — as everywhere
else in this repo for a uniform-side rule (`T50`, `T52`, `T208`, …) — the rule is spelled with
`.left` throughout.  Unlike `T417` this is *not* a mixed-side rule, so there is no ambiguity: the
`.left` and `.right` spellings are each other read at `Rᵐᵒᵖ`.

**Source.** DART's citation `CITE_000418` is W. K. Nicholson and M. F. Yousif, *On perfect
simple-injective rings*, Proc. Amer. Math. Soc. **125** (1997), 979–985, **Proposition 2,
p. 981**: *"Let `R` be a semiprimary ring.  Then `R` is right self-injective if and only if `R` is
right simple-injective."*  DART's rule is the (←) half; the (⟹) half is `P107_left_of_P80_left`
in `DartLean/Slop/Injectivity/SimpleInjective.lean`, proved there and needing no hypothesis on `R`
(DART gets it from `LOG_000091` + `LOG_000159`).

**The semiprimary hypothesis is load-bearing.**  The same paper closes with *"Conjecture. A left
perfect, right simple-injective ring is right self-injective"* (p. 985), so the obvious weakening
of `semiprimary` to `left perfect` turns this row into an open problem.  Nor is simple-injectivity
alone enough: Example 3, p. 984 (after Levy; cf. Hajarnavis–Norton) is a commutative, semiperfect,
simple-injective, Kasch ring with essential socle and `J² = J` that is not self-injective.  And
the hypothesis is not vacuous: Example 5, p. 984 (Camillo) is a commutative local semiprimary
principally injective ring that is *not* simple-injective.

**Proof.**  Not via Proposition 1 of the cited PAMS paper (i-pairs, Nakayama permutation, Kasch,
GPF) — none of that is needed.  Nicholson and Yousif reprove the result as **Theorem 6.47, p. 156**
of *Quasi-Frobenius Rings* (CUP 2003) from the **Baba–Oshiro lemma** (their Lemma 6.46, = Baba and
Oshiro, *On a theorem of Fuller*, J. Algebra **154** (1993), Proposition 2) plus **Lemma 6.11**,
and that is the route formalized here, in `DartLean/Slop/Injectivity/BabaOshiro.lean`:

* `le_of_isSimpleModule_of_le_span` — Lemma 6.11: a simple left ideal inside `R e` (`e` local)
  lies inside *every* nonzero left ideal inside `R e`;
* `exists_mul_of_pow_jacobson_mul_le_ker` — the Baba–Oshiro induction on the `J(R)`-adic
  filtration of the domain, run with `M = R` rather than `M = R f`, which makes Azumaya's lemma
  and Lemma 6.45 unnecessary;
* `baer_of_isSemiprimaryRing_of_simpleInjective` — Theorem 6.47, assembled over a complete family
  of local idempotents (`exists_local_idempotents`).

**Status.** Proved. -/
@[dart_ring_theorem]
theorem T463 : P20 R ∧ P107.left R → P80.left R := fun ⟨hsp, hsi⟩ =>
  (P80_left_iff R).mpr (DartLean.baer_of_isSemiprimaryRing_of_simpleInjective hsp hsi)

end DartLean
