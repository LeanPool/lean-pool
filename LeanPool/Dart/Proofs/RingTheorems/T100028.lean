/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.CompositionLength

/-! # Database of Ring Theory logic entry 100028 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is not Artinian on the left `<==>` has composition length `$\infty$` on the left."*



**Why it is worth adding.** The Hopkins–Levitzki companion to **T100027**, and by far the bigger of
the two in reach: no rule in DaRT's base concludes a composition length at all (`LOG_000545` is
the only rule that mentions `DIM_000002`, and only as a hypothesis). 167 rings are recorded **not**
left Artinian; only 70 of them carry `DIM_000002 left = $\infty$`, so the remaining **97 have no
`DIM_000002` row whatsoever**. The rule fills all 97 and their right-hand analogues, roughly
doubling the populated part of that column. The rule is new on all four
variants (forward/reverse × left/right).

**One row, not two.** Both ends are sided (`PROP_000063` is `symmetric: false` and so is
`DIM_000002`), hence `symmetric: false`: the engine supplies the right-handed rule, which is this
statement for `Rᵐᵒᵖ` — `T100028_op` below.

**Generality.** The statement is already
hypothesis-free over an arbitrary ring (the zero ring is Artinian and has
length `0`) and already an `↔` (`variety: 1`), so there is nothing to drop or weaken. It is also
maximally general in Mathlib's terms: `Module.length R M = ⊤ ↔ ¬ IsFiniteLength R M`
(`Module.length_ne_top_iff`) holds for any module, and all the ring-specific content is
Hopkins–Levitzki (`isArtinianRing_iff_isFiniteLength`), i.e. that for a ring with `1`,
left Artinian already forces left Noetherian.

In particular the hypothesis cannot be traded for `¬PROP_000064` (Noetherian): that would give
only the `←` half, since `ℤ` is Noetherian with infinite length. (`CompositionLength.lean`
records that one-directional version separately as `length_self_eq_top_of_not_P64_left`.)

**Citation.** Hopkins–Levitzki being "already in Mathlib" is not a reason to skip a citation — it
is a genuinely named 1939 theorem (C. Hopkins and J. Levitzki, independently), not a definitional
unfolding, and deserves one on the same footing as any other real result formalized in this repo.
F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13 (1992),
pp. 136–137 define composition length with "If a module M is not of finite length, we say it is of
infinite length and write c(M) = ∞" (DaRT's `$\infty$`); Proposition 11.1 (p. 134) gives that `M`
has a composition series iff it is artinian and noetherian, and Theorem 15.20 [Hopkins] (p. 172)
that a left artinian ring is left noetherian. Applied to `M = RR` this is
`IsFiniteLength R R ↔ IsArtinianRing R` (Mathlib's `isArtinianRing_iff_isFiniteLength`).
See `CITE.yaml` (`PUB_000022`, DaRT's own upstream record for this book).

*Checked against the ring table:* no counterexample and no clash — no ring recorded left Artinian
carries left length `$\infty$`, and no ring recorded non-left-Artinian carries a finite left
length. The value string is uniform across the column (all 138 infinite entries are literally
`$\infty$`, with no TeX variants — cf. **H48**), so the ground `"$\infty$"` in the rule matches
what is stored. -/
@[dart_ring_theorem]
theorem T100028 : ¬ P63.left R ↔ Module.length R R = ⊤ :=
  (length_self_eq_top_iff_not_P63_left R).symm

/-- The right-handed row that DaRT's `compile_rules` generates from `T100028`'s `symmetric:
false`: *"ring is not Artinian on the right `<==>` has composition length `$\infty$` on the
right."* DART's *right* `DIM_000002` value is `Module.length Rᵐᵒᵖ Rᵐᵒᵖ`, and `P63.right` is by
definition `IsArtinianRing Rᵐᵒᵖ`, so this is `T100028` applied to `Rᵐᵒᵖ`. See `T100028`. -/
theorem T100028_op : ¬ P63.right R ↔ Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  (length_op_eq_top_iff_not_P63_right R).symm

end DartLean
