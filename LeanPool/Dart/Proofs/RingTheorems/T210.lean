/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P102.Def
public import LeanPool.Dart.Proofs.RingTheorems.T87
public import LeanPool.Dart.Proofs.RingTheorems.T91
public import LeanPool.Dart.Proofs.RingTheorems.T198
public import LeanPool.Dart.Proofs.RingTheorems.T201
public import LeanPool.Dart.Proofs.RingTheorems.T202
public import LeanPool.Dart.Proofs.RingTheorems.T229

/-! # Database of Ring Theory logic entry 000210 -/

@[expose] public section

universe u

namespace DartLean

namespace T210

variable {R : Type u} [Ring R]

/-- The one-sided-perfect core of `LOG_000210` (perfect on the right): two-sided cogenerator plus
right perfect gives quasi-Frobenius. Composes `T202` (cogenerator ⟹ Kasch, both sides), `T87`
(PF `↔` opposite-side Kasch ∧ same-side cogenerator, applied on each side to extract
    self-injectivity
on both sides), `T91` (self-injective ⟹ FI-injective, both sides), `T229` (FI-injective ∧ Kasch,
both sides, `⟹` dual, both sides) and `T201` (dual, both sides, `⟹` Ikeda–Nakayama, both sides),
finally consumed by `T198` together with the right-perfect hypothesis. -/
theorem core (hcogL : P102.{u}.left R) (hcogR : P102.{u}.right R)
    (hperfR : P82.right R) : P19 R := by
  have hkL : P81.left R := T202 hcogL
  have hkR : P81.right R := T202 (R := Rᵐᵒᵖ) hcogR
  have hpfL : P78.left R := (T87 (R := R)).mpr ⟨hkR, hcogL⟩
  have hpfR : P78.right R := (T87 (R := Rᵐᵒᵖ)).mpr ⟨RingProperty.right_op_of_left R hkL, hcogR⟩
  obtain ⟨hsiL, -⟩ := id hpfL
  obtain ⟨hsiR, -⟩ := id hpfR
  have hfiL : P108.left R := T91 hsiL
  have hfiR : P108.right R := T91 (R := Rᵐᵒᵖ) hsiR
  have hdual : P91.left R ∧ P91.right R := (T229 (R := R)).mpr ⟨⟨hfiL, hfiR⟩, ⟨hkL, hkR⟩⟩
  have hIN : P106.left R ∧ P106.right R := T201 hdual
  exact T198 ⟨hIN, hperfR⟩

end T210

variable {R : Type u} [Ring R]

/-- DART `LOG_000210`, citing Lam, *Lectures on Modules and Rings* (GTM 189), p. 540, Exercise 19.31
(Osofsky): *"Let `R` be a cogenerator ring. If `R` is 1-sided perfect, show that `R` is QF."*
Verbatim: *"ring is cogenerator ring on the left and right AND ring is perfect on the left or right
`===>` ring is quasi-Frobenius."*

Raw DART: `hyps = ring_deduced("has",1,102) AND ring_deduced("has",4,82)`,
`concs = ring_deduced("has",0,19)`. Side `1` on `P102` is the two-sided conjunction
`P102.left R ∧ P102.right R`; side `4` on `P82` is the disjunction `P82.left R ∨ P82.right R`;
`P19` is a `SymmetricRingProperty`, so the conclusion is unsuffixed.

**Chain.** `T210.core` proves the right-perfect case (see its docstring for the six-theorem
composition, exactly `T87`, `T91`, `T198`, `T201`, `T202`, `T229` from the `derived_from`
set — `T86` is not needed, since the self-injectivity component of `P78.left`/`P78.right` is
extracted by unfolding `P78`'s own definition rather than by re-deriving it from essential-socle
data). Since `P102.left R ∧ P102.right R` is itself invariant under `R ↦ Rᵐᵒᵖ` (swapping the two
conjuncts) and `P19` is symmetric, the left-perfect case follows by running `T210.core` at `Rᵐᵒᵖ`
and transporting the conclusion back along `SymmetricRingProperty.symmetric_iff'`. -/
@[dart_ring_theorem]
theorem T210 : (P102.{u}.left R ∧ P102.{u}.right R) ∧ (P82.left R ∨ P82.right R) →
    P19 R := by
  rintro ⟨⟨hcogL, hcogR⟩, hperf | hperf⟩
  · refine (SymmetricRingProperty.symmetric_iff' R P19).mpr ?_
    exact T210.core (R := Rᵐᵒᵖ) hcogR (RingProperty.right_op_of_left R hcogL)
      (RingProperty.right_op_of_left R hperf)
  · exact T210.core hcogL hcogR hperf

end DartLean
