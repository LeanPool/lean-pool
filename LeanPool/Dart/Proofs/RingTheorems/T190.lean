/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.Proofs.Modules.Semihereditary
public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.RingProperties.P71.Def

/-! # Database of Ring Theory logic entry 000190 -/

@[expose] public section

universe u

namespace DartLean

namespace T190Aux

variable {R : Type u} [Ring R]

/-- **Semiprimary + left semihereditary ⟹ left hereditary.**

This is the implication (1) ⟹ (2) of Lam, *Lectures on Modules and Rings* (5.72) — the theorem
DART cites for `LOG_000190` (`CITE_000032` = "Auslander's Theorem", Lam p. 188).  Lam's route is
homological (`J` flat, then flat ⟹ projective over a perfect ring by Bass's Theorem P, then
`gl.dim R = pd (R ⧸ J) ≤ 1`), and Mathlib's `Module.Flat` is unavailable here because it requires
a commutative base ring.

`DartLean/Slop/Modules/Semihereditary.lean` proves it without any homological algebra
(`projective_of_isSemiprimaryRing`): a semiprimary ring is left perfect, so a left ideal `I` has
a projective cover `f : P ↠ I`; its kernel is superfluous, hence inside `rad P = J(R) • P`; the
semihereditary hypothesis, through the equational criterion for flatness applied by hand
(`ker_inf_smul_le_smul_ker`), gives `ker f ≤ J(R) • ker f`; and Nakayama for the left T-nilpotent
radical of a left perfect ring gives `ker f = 0`, so `I ≅ P` is projective. -/
theorem T190_hereditary_of_left_semihereditary
    (hsh : P71.left R) (hsp : P20 R) : P70.left R :=
  projective_of_isSemiprimaryRing hsh hsp

/-- **Small's left/right transfer**: over a *semiprimary* ring, right semihereditary implies
left semihereditary.

This is what makes DART's `LOG_000190` a genuinely two-sided statement: its hypothesis is a
disjunction ("semihereditary on the left **or** right") while its conclusion is a conjunction
("hereditary on the left **and** right"), so the two sides have to be tied together somewhere.

DART cites Lam (5.72) ("Auslander's Theorem", `CITE_000032` = Lam p. 188), which ties the sides
together at the *global dimension* level.  The tie used here is the cheaper one: Small's theorem
(Lam (7.64), the same theorem that proves `LOG_000263`) says that a ring all of whose matrix
rings are orthogonally finite is left semihereditary iff it is right semihereditary — and
semiprimarity, being Morita-invariant, does pass to matrix rings
(`orthogonallyFinite_matrix_of_isSemiprimaryRing`).  Note that plain orthogonal finiteness of `R`
would *not* be enough: it does not pass to matrix rings (Shepherdson's example, Lam §6).  Small
records the same reduction in the closing remark of Small 1967: the
property "every `Tₙ` is orthogonally finite" pulls back along a ring map whose kernel lies in the
Jacobson radical, which for a semiprimary ring is the map onto the semisimple `R ⧸ J(R)`. -/
theorem T190_left_semihereditary_of_right
    (hsh : P71.right R) (hsp : P20 R) : P71.left R :=
  isLeftSemihereditaryRing_of_op_of_orthogonallyFinite hsh fun n =>
    orthogonallyFinite_matrix_of_isSemiprimaryRing hsp n

end T190Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000190`: "ring is semihereditary on the left or right AND ring is semiprimary
⟹ ring is hereditary on the left and right".

`P71` (semihereditary) and `P70` (hereditary) are plain, non-symmetric `RingProperty`s, so the
sidedness in DART's rule is real content and is written out explicitly here: the hypothesis is
the *disjunction* `P71.left R ∨ P71.right R` (DART side code 4) together with `P20 R`
(semiprimary, a `SymmetricRingProperty`, DART side code 0), and the conclusion is stated
left-handed as `P70.left R` (DART side code 1, "left and right"). Because the hypothesis is
*symmetric under `R ↦ Rᵐᵒᵖ`* — swapping the two disjuncts — the right-handed half of the
conclusion follows from this same theorem instantiated at `Rᵐᵒᵖ`; that is spelled out below as
`T190'`, so the full "left and right" conclusion of DART's rule is covered.

The rule is Lam,
*Lectures on Modules and Rings* (5.72) (Auslander's theorem for semiprimary rings), exactly the
source DART cites. The proof splits into the two auxiliary theorems above:
`T190Aux.T190_hereditary_of_left_semihereditary` (semiprimary + semihereditary ⟹ hereditary, on
one side) and `T190Aux.T190_left_semihereditary_of_right` (Small's left/right transfer, which
ties the two sides of DART's disjunctive hypothesis together). Both live in
`DartLean/Slop/Modules/Semihereditary.lean`, which also carries `LOG_000263`.

The left-handed conclusion is `T190_left` below; the right-handed half follows from `T190_left`
instantiated at `Rᵐᵒᵖ` (the hypothesis disjunction is invariant under passing to the opposite ring,
and `P20` is a `SymmetricRingProperty`), so the full "left and right" conclusion of DART's rule is
`T190` itself. -/
private theorem T190_left : (P71.left R ∨ P71.right R) ∧ P20 R → P70.left R := by
  rintro ⟨hsh | hsh, hsp⟩
  · exact T190Aux.T190_hereditary_of_left_semihereditary hsh hsp
  · exact T190Aux.T190_hereditary_of_left_semihereditary
      (T190Aux.T190_left_semihereditary_of_right hsh hsp) hsp

@[dart_ring_theorem]
theorem T190 : (P71.left R ∨ P71.right R) ∧ P20 R → P70.left R ∧ P70.right R := by
  intro h
  refine ⟨T190_left h, ?_⟩
  obtain ⟨hsh, hsp⟩ := h
  refine T190_left (R := Rᵐᵒᵖ) ⟨?_, P20.symmetric hsp⟩
  rcases hsh with hsh | hsh
  · exact Or.inr (RingProperty.right_op_of_left R hsh)
  · exact Or.inl hsh

end DartLean
