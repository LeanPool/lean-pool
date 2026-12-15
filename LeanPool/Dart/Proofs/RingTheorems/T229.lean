/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.FIInjective
public import LeanPool.Dart.Proofs.RingTheorems.T121

/-! # Database of Ring Theory logic entry 000229 -/

@[expose] public section

universe u

namespace DartLean

namespace T229

variable {R : Type u} [Ring R]

/-- **A dual ring is left F-injective.**  Nicholson & Yousif, *Quasi-Frobenius Rings*,
Proposition 6.17(3), p. 142.

Both sides of the duality hypothesis are genuinely needed; see the module docstring below.
The *right* dual condition supplies **left**
P-injectivity (N&Y p. 143: "each right dual ring is clearly left P-injective"), which handles a
principal left ideal; the two together supply `r(A ⊓ B) = r(A) + r(B)` (Proposition 6.17(1)),
which glues the principal pieces.  The proof lives in `DartLean/Slop/Injectivity/FIInjective.lean`
    as
`FIInjective.p108_left_of_dual`. -/
theorem fiInjective_of_dual (hl : P91.left R) (hr : P91.right R) : P108.left R :=
  FIInjective.p108_left_of_dual (isLeftDualRing_iff.mp hl) (isRightDualRing_of_P91 hr)

/-- **A left F-injective, left Kasch ring is left dual.**  Nicholson & Yousif, *Quasi-Frobenius
Rings*, Lemma 6.13 (1)⇒(3), p. 138, mirrored; proved as
`FIInjective.isLeftDualRing_of_p108_of_p81`.

Note this half *is* same-handed, so it needs only the one-sided hypotheses. -/
theorem dual_of (h : P108.{u}.left R ∧ P81.left R) : P91.left R :=
  isLeftDualRing_iff.mpr (FIInjective.isLeftDualRing_of_p108_of_p81 h.1 h.2)

end T229

variable {R : Type u} [Ring R]

/-- DART `LOG_000229`: "ring is dual on the left and right `<==>` ring is FI-injective on the
left and right AND ring is Kasch on the left and right".

**Sidedness — this statement was previously mis-transcribed.**  In
`~/Development/dart_data/db/ringapp/logic/LOG_000229.yaml` all three occurrences carry side code
`1` = "on the left **and** right":

    hyps:  ring_deduced("has",1,91)
    concs: ring_deduced("has",1,108) AND ring_deduced("has",1,81)

so DART asserts the equivalence of the *conjunctions*.  Rendering
every occurrence as `.left` is not DART's rule: it assumes less on the hypothesis side of
`⟹` and concludes more, and that collapsed statement is in fact **false** in its `⟹` half — see
below.  The statement below is the faithful one.

**Why the collapsed one-sided `⟹` is not a theorem.**  N&Y record (p. 143) that "each **right**
dual ring is clearly **left** P-injective and **right** Kasch": the injectivity conclusion of
one-sided duality lands on the *opposite* side.  That is forced by the definitions — left
P-injectivity of `R` says `l(a) ⊆ l(y) ⟹ y ∈ aR`, a statement about *right* ideals being
annihilators, i.e. a *right* duality condition.  So "left dual `⟹` left FI-injective" has no
support in the literature, and the only classical proof of two-sided F-injectivity (Proposition
6.17(3), due to Hajarnavis–Norton) runs through Proposition 6.17(1), `l(⋂ Tᵢ) = Σ l(Tᵢ)`, whose
proof consumes `rl(T) = T` **and** `lr(L) = L`.  The Lean proof here uses both sides in exactly
those two places.

**DART is correct.**  `⟹` is N&Y Proposition 6.17(3) (F-injectivity) together with the p. 143
remark that every dual ring is two-sided Kasch; `←` is N&Y Theorem 6.18 (1)⇔(2), which here is
obtained more directly by applying Lemma 6.13 (1)⇒(3) on each side separately — F-injective
implies simple injective, since a simple image is cyclic hence finitely generated.

**Handedness bookkeeping.**  `P91`, `P108` and `P81` are all plain `RingProperty`s, so
`P.right R` is by definition `P.toPred Rᵐᵒᵖ`; each one-sided lemma above is therefore applied
twice, once at `R` and once at `Rᵐᵒᵖ`, with `RingProperty.right_op_of_left` supplying
`P91.right Rᵐᵒᵖ` from `P91.left R`. -/
@[dart_ring_theorem]
theorem T229 : (P91.left R ∧ P91.right R) ↔
    ((P108.{u}.left R ∧ P108.{u}.right R) ∧ (P81.left R ∧ P81.right R)) := by
  constructor
  · rintro ⟨hl, hr⟩
    have hlop : P91.left Rᵐᵒᵖ := hr
    have hrop : P91.right Rᵐᵒᵖ := RingProperty.right_op_of_left R hl
    exact ⟨⟨T229.fiInjective_of_dual hl hr, T229.fiInjective_of_dual hlop hrop⟩,
      ⟨DartLean.T121 hl, DartLean.T121 hr⟩⟩
  · rintro ⟨⟨hfl, hfr⟩, ⟨hkl, hkr⟩⟩
    exact ⟨T229.dual_of ⟨hfl, hkl⟩, T229.dual_of ⟨hfr, hkr⟩⟩

end DartLean
