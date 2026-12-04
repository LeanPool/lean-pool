/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.Proofs.RingProperties.P15.Def
public import LeanPool.Dart.Proofs.Regular.OreIBN

/-! # Database of Ring Theory logic entry 000054 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000054`: a Bezout domain is a semi free ideal ring (a *semifir*).

`P68` is `IsDomain R ∧ IsBezout R` (a plain `RingProperty`, so the hypothesis is `P68.left R`;
DART states it "on the left or right" and the left-handed reading is the one formalized here).
`P15` is Cohn's semifir, a `SymmetricRingProperty`, spelled out as two clauses: every finitely
generated (left) ideal is free, and `R` has invariant basis number.

* **First clause — proved.**  A finitely generated ideal of a Bezout ring is principal,
  `I = R * a`.  If `a = 0` then `I = ⊥`, which is free (on the empty basis).  If `a ≠ 0` then
  `r ↦ r * a` is an `R`-linear map `R → R` that is injective (`R` is a domain, so `a` is
  cancellable) with range exactly `I`, hence an isomorphism `R ≃ₗ[R] I`, and `I` is free
  because `R` is.
* **Second clause — proved** (`invariantBasisNumber_of_isBezout_isDomain`, in
  `DartLean/Slop/Regular/OreIBN.lean`).  A left Bezout domain satisfies the left Ore condition, so
    it
  embeds in its division ring of left fractions `R[R⁰⁻¹]`; IBN transfers backwards along *any*
  ring homomorphism into a ring with IBN, by mapping an invertible pair of rectangular matrices
  entrywise.  This sidesteps Mathlib's open TODO at `LinearAlgebra/Dimension/Localization.lean`
  (the `StrongRankCondition` half of Lam Exercise 10.21), which is *not* needed for IBN. -/
private theorem T54_left : P68.left R → P15 R := by
  dsimp [P68, P15, P44]
  rintro ⟨hdom, hbez⟩
  have := hdom
  have := hbez
  refine ⟨?_, ?_⟩
  · -- Every f.g. ideal is principal, and a principal ideal of a domain is free of rank ≤ 1.
    intro I hI
    obtain ⟨a, ha⟩ := (IsBezout.isPrincipal_of_FG I hI).principal
    by_cases ha0 : a = 0
    · rw [ha, ha0, Submodule.span_zero_singleton]
      infer_instance
    · -- `f : r ↦ r * a` is left `R`-linear, injective, with range `I`.
      let f : R →ₗ[R] R :=
        { toFun := fun r => r * a
          map_add' := fun s t => add_mul s t a
          map_smul' := fun c s => by simp [smul_eq_mul, mul_assoc] }
      have hinj : Function.Injective f := by
        intro s t hst
        exact mul_right_cancel₀ ha0 hst
      have hrange : LinearMap.range f = I := by
        rw [ha]
        ext r
        simp only [LinearMap.mem_range, Submodule.mem_span_singleton, f, LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul]
      exact Module.Free.of_equiv
        ((LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hrange))
  · -- `InvariantBasisNumber R`, via the Ore localization. See `DartLean/Slop/Regular/OreIBN.lean`.
    exact invariantBasisNumber_of_isBezout_isDomain

/-- DART `LOG_000054`: a Bezout domain (on the left **or** on the right) is a semifir.

DART records the hypothesis with side code 4, "on the left or right", so the statement is the
disjunctive one.  The right-handed branch transports because the conclusion `P15` is a
`SymmetricRingProperty` (Cohn's left-right symmetry of semifirs): a right Bezout domain is a left
Bezout domain over `Rᵐᵒᵖ`, `T54_left` gives `P15 Rᵐᵒᵖ`, and `symmetric_iff` brings it back to `R`.

**DART-accuracy note.**  `LOG_000054` carries `citation: []` — DART asserts this rule with no
reference of its own.  Nothing here contradicts it (the rule is true, and is proved outright
below), but the row itself supplies no source.

DART *does* cite the fact elsewhere, on a stronger sibling row: `LOG_000186`
("ring is Bezout domain on the right ↔ ring is Ore domain on the right AND ring is semi free
ideal ring") carries `CITE_000016` = `PUB_000011` p. 121 = P. M. Cohn, *Free Ideal Rings and
Localization in General Rings*, CUP 2006.  `LOG_000054` is the forward half of `LOG_000186`, so
that is the reference for this row too — **but the linkage 054 → 186 is this repo's
identification, not something DART records**; DART leaves row 054 uncited.

Two further DART bookkeeping oddities, reported but not defects: `LOG_000053` (Bezout domain ⟹
Ore domain, the exact content of `nonempty_oreSet_of_isBezout`) is likewise `citation: []`; and
rows 053/186 use side code 3 ("on the right") while row 054 uses side code 4 ("left or right"),
even though all three are consequences of the same symmetric theorem. -/
@[dart_ring_theorem]
theorem T54 : P68.left R ∨ P68.right R → P15 R := by
  rintro (h | h)
  · exact T54_left h
  · exact (SymmetricRingProperty.symmetric_iff R P15).mpr (T54_left (R := Rᵐᵒᵖ) h)

end DartLean
