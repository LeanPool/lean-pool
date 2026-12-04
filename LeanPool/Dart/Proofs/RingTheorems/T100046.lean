/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.ACCAnnihilator
public import LeanPool.Dart.Proofs.RingTheorems.T253

/-! # `T100046`: `LOG_000253` split into its two independently sharper halves


DART's `LOG_000253` is recorded as *finite uniform dim(right) ∧ nonsingular(right) ∧ semiprime
`<==>` Goldie(right) ∧ semiprime*, `variety: 1`, proved here as `T253`
(`DartLean/Slop/RingTheorems/T253.lean`).  **Neither direction needs both extra hypotheses, and
they drop different ones**, so the recorded equivalence is the conjunction of two strictly sharper
one-way rules:

| file | row | Lean |
|------|-----|------|
| `LOG.yaml`   | `has(3,85) ∧ has(3,73) ⟹ has(3,86)` (no `semiprime`)      | `T100046` (core
    `T100046_mirror`) |
| `LOG_2.yaml` | `has(3,89) ∧ has(0,11) ⟹ has(3,73)` (no finite uniform dim) | `T100046_2` (core
    `T100046_2_mirror`) |

`LOG_2.yaml`'s hypothesis names the half of Goldie that the `←` direction actually consumes with
`PROP_000089` (ACC annihilator); DART already derives `PROP_000086 ↔ PROP_000085 ∧ PROP_000089`
in both directions, so nothing new is needed to see that the two rows together give `LOG_000253`
back.

**Sidedness.**  `P85`, `P73`, `P86` and `P89` are plain `RingProperty`s carrying DART side
code `3` here, which is `.right` directly (`.right := toPred Rᵐᵒᵖ`, never mirrored); `P11`
(semiprime) is a `SymmetricRingProperty` with side code `0`.  Each row is therefore its
left-handed core instantiated at `R := Rᵐᵒᵖ`, exactly as `T253` is obtained from `T253_mirror`.
-/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]



/-! ## Row 1: finite uniform dimension + nonsingular ⟹ Goldie (no semiprimeness) -/

/-- The left-handed core of `T100046`: **finite left uniform dimension + left nonsingular ⟹ left
Goldie**, with no semiprimeness hypothesis.

`P86.left R` is by definition `P85.left R ∧ WellFoundedGT (LeftAnnihilatorPoset R)`, so the
first conjunct is the hypothesis verbatim and the content is the second, which is
`wellFoundedGT_leftAnnihilator_of_isLeftNonsingular`
    (`DartLean/Slop/ChainConditions/UniformDimension.lean`): in a
left nonsingular ring every left annihilator is a *closed* left ideal, and closed submodules
satisfy ACC as soon as there is no infinite independent family. -/
theorem T100046_mirror : P85.left R ∧ P73.left R → P86.left R := by
  dsimp [P85, P73, P86, RingProperty.left]
  rintro ⟨h85, h73⟩
  exact ⟨h85, wellFoundedGT_leftAnnihilator_of_isLeftNonsingular h85 h73⟩

/-- **`T100046`** (`LOG.yaml`): *"ring is finite uniform dimension on the right AND ring is
nonsingular on the right `===>` ring is Goldie on the right."*

**What it strengthens.**  This is the `⟹` direction of `LOG_000253` with the `PROP_000011`
(semiprime) conjunct **dropped** — `T253_mirror`'s own proof of that direction already never
touches it (see the comment on its `rintro`).  The semiprime conjunct is not needed on the
conclusion side either, since `PROP_000086` is only "finite uniform dimension + ACC on
annihilators"; it is `LOG_000253`'s *other* direction that genuinely needs it, and that is
`LOG_2.yaml` below.

**Citation.**  T. Lam, *Lectures on Modules and Rings* (DART's `PUB_000001`), **Corollary
(7.51)', p. 262**: *"Let `R` be any right nonsingular ring with `u.dim R_R = n < ∞`.  Then any
chain of right (resp. left) annihilators in `R` has length ≤ n.  In particular, `R` satisfies both
ACC and DCC on right (resp. left) annihilators."*  That is exactly this row (no semiprimeness),
and it is the reference Lam himself gives for the corresponding step of Goldie's Theorem — see the
proof of (11.13) on p. 325, *"(4)⟹(3) from (7.51)'"*.  Lam's (7.51)' rests on Lemma **(7.51)**,
p. 262 (*"for any set `S` in a right nonsingular ring `R`, the right annihilator `annr(S)` is
essentially closed in `R_R`"*), which is what `isClosedSubmodule_leftAnnihilator` formalizes.
DART's own `CITE_000063` for `LOG_000253` is Lam p. 324 — (11.9), the *definition* of a right
Goldie ring, and (11.13), Goldie's Theorem, i.e. the page for the unweakened `↔`; p. 262 is where
this half is stated on its own.

**No further strengthening taken.**  Both remaining hypotheses are load-bearing, and DART's own
ring table witnesses it: `RING_000031` (Bergman's primitive finite uniform dimension ring) records
`has(3,85)` with `lacks(3,86)`, so `P73` cannot be dropped; `RING_000015` (the full linear ring of
a countable-dimensional `ℚ`-vector space) records `has(3,73)` with `lacks(3,86)`, so `P85` cannot
be dropped.  Nor is there a free converse to fold in: `P86` contains `P85` outright, and
`P86 ⟹ P73` is false without semiprimeness — `RING_000010` (`ℤ/(p^k)`, `k > 1`) is Goldie and
not right nonsingular — which is exactly what `LOG_2.yaml` below supplies. -/
@[dart_ring_theorem]
theorem T100046 : P85.right R ∧ P73.right R → P86.right R :=
  T100046_mirror (R := Rᵐᵒᵖ)

/-! ## Row 2: ACC on annihilators + semiprime ⟹ nonsingular (no finite uniform dimension) -/

/-- The left-handed core of `T100046_2`: **ACC on left annihilators + semiprime ⟹ left
nonsingular**, with no finite-uniform-dimension hypothesis.

`P89.left R` is DART's ACC-annihilator condition in `ℕ`-chain form;
    `wellFoundedGT_leftAnnihilatorPoset`
(`DartLean/Slop/Annihilators/ACCAnnihilator.lean`) upgrades it to `WellFoundedGT
    (LeftAnnihilatorPoset R)`,
which is the shape `isLeftNonsingular_of_semiprime_of_wellFoundedGT_leftAnnihilator`
(`DartLean/Slop/RingTheorems/T253.lean`) takes. -/
theorem T100046_2_mirror : P89.left R ∧ P11 R → P73.left R := by
  dsimp [P73, P11, RingProperty.left]
  rintro ⟨h89, h11⟩
  exact isLeftNonsingular_of_semiprime_of_wellFoundedGT_leftAnnihilator
    (wellFoundedGT_leftAnnihilatorPoset h89) h11

/-- **`T100046_2`** (`LOG_2.yaml`): *"ring has ACC annihilator on the right AND ring is semiprime
`===>` ring is nonsingular on the right."*

**What it strengthens.**  This is the `←` direction of `LOG_000253` with the `PROP_000085`
(finite uniform dimension) conjunct **dropped**, and with `PROP_000086` (Goldie) replaced by the
only half of it the proof uses, `PROP_000089` (ACC annihilator) — again exactly what
`T253_mirror`'s proof of that direction does.  DART derives `PROP_000086 ↔ PROP_000085 ∧
PROP_000089` already, so this needs no new column.

**Citation.**  T. Lam, *Lectures on Modules and Rings* (DART's `PUB_000001`), **Corollary (7.19),
p. 253**: *"Let `R` be a semiprime ring that satisfies ACC on right annihilators of elements.
Then `R` is right nonsingular."*  Lam's hypothesis is *weaker* than this row's (annihilators of
elements only, a sub-poset of all right annihilators), so this row is weaker than what the source
claims.  The Lean route is Lam's other one: **Theorem (7.15)(2) (Mewborn–Winton), p. 252**, *"if
`R` satisfies ACC on right annihilators then `Z(R_R)` is a nilpotent ideal"* — formalized as
`isNilpotent_of_wellFoundedGT_leftAnnihilator` (`DartLean/Slop/Annihilators/Singular.lean`) —
    followed by
`eq_bot_of_isNilpotent_of_semiprime`, killing a nilpotent right-multiplication-closed left ideal
in a semiprime ring.

**No further strengthening taken here, but one is visible.**  Lam's (7.19) shows the hypothesis
can be weakened from `PROP_000089` to "ACC on annihilators of *elements*", which DART has no column
for — so it is not statable as a DART row, and it is not attempted.  Both hypotheses as recorded
are load-bearing, again witnessed by DART's own ring table: `RING_000010` (`ℤ/(p^k)`, `k > 1`) is
Artinian, hence records `has(3,89)`, and records `lacks(3,73)`, so `semiprime` cannot be dropped;
`RING_000031` records `has(0,11)` and `lacks(3,89)` with `lacks(3,73)`, so `PROP_000089` cannot be
dropped.  There is no converse to fold in either: `RING_000015` records `has(0,11)` and `has(3,73)`
with `lacks(3,89)`, so semiprime plus nonsingular does *not* give the annihilator chain condition
back. -/
@[dart_ring_theorem]
theorem T100046_2 : P89.right R ∧ P11 R → P73.right R := fun ⟨h89, h11⟩ =>
  T100046_2_mirror (R := Rᵐᵒᵖ) ⟨h89, (SymmetricRingProperty.symmetric_iff R P11).mp h11⟩

end DartLean
