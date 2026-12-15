/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.ChainConditions.BassTheoremP

/-! # Database of Ring Theory logic entry 000104 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Core (left-handed) half of DART `LOG_000104`: a **left perfect** ring is strongly π-regular.

Lean defines `P82.left R` by Bass's criterion, Theorem P, condition (1):
`IsArtinianRing (R ⧸ Ring.jacobson R)` (semilocal) together with left T-nilpotence of `J(R)`
(every sequence `f : ℕ → J(R)` has some initial product `f 0 * f 1 * ⋯ * f n = 0`).
Bass defines left perfectness by projective covers of all left modules (condition (2)).

`P45 R` asks that for every `x` some power satisfies `xⁿ = xⁿ⁺¹ * y`, i.e. that the
descending chain of principal **right** ideals `xR ⊇ x²R ⊇ ⋯` stabilizes.

The implication (1) ⟹ (6) of **Bass's Theorem P** gives DCC on principal right ideals.
`IsLeftPerfectRing.isDCCPrincipalRight` proves that implication, and
`IsLeftPerfectRing.exists_pow_eq_pow_succ_mul` applies it to the powers chain.
See also Lam, *A First Course in Noncommutative Rings* (2nd ed.), (23.20) and (24.25),
(1) ⟹ (2) in both, with the sides reversed. -/
private theorem T104_of_left (h : P82.left R) : P45 R := by
  dsimp [P82, P45] at h ⊢
  obtain ⟨hsemilocal, hTnil⟩ := h
  exact fun x =>
    (isLeftPerfectRing_iff_isArtinianRing.mpr ⟨hsemilocal, hTnil⟩).exists_pow_eq_pow_succ_mul x

/-- DART `LOG_000104`: *"ring is perfect on the left or right ===> ring is strongly π-regular."*

DART records the hypothesis `PROP_000082` (perfect) with side code `4` ("on the left or right"),
i.e. a genuine *disjunction* of the two one-sided readings — not the `L&R` conjunction. DART marks
`PROP_000082` `symmetric: false` (left perfect ≠ right perfect; the asymmetry is exactly the
left/right T-nilpotence of `J(R)` in Bass's theorem), so `P82` is a plain `RingProperty` and the
hypothesis must be spelled `P82.left R ∨ P82.right R`.

The conclusion `PROP_000045` (strongly π-regular) *is* symmetric — `P45 : SymmetricRingProperty`,
DART's `symmetric: true`, classically Dischinger's theorem (1976) — which is what lets the
disjunctive hypothesis collapse to a single conclusion `P45 R` rather than the weaker
`P45.left R ∨ P45.right R`. The left branch is `T104_of_left`; the right branch is
`T104_of_left` instantiated at `Rᵐᵒᵖ` (`P82.right R` is by definition `P82.left Rᵐᵒᵖ`),
    transported
back along `SymmetricRingProperty.symmetric_iff`.

The right branch really does need `P45`'s symmetry (Dischinger's theorem, formalized in
`DartLean/Slop/RingProperties/P45/Def.lean`): without it, right perfect only gives DCC on
principal *left* ideals, i.e. the mirror-image form `xⁿ ∈ R xⁿ⁺¹`. -/
@[dart_ring_theorem]
theorem T104 : (P82.left R ∨ P82.right R) → P45 R := by
  rintro (h | h)
  · exact T104_of_left h
  · exact (P45.symmetric_iff R).mpr (T104_of_left (R := Rᵐᵒᵖ) h)

end DartLean
