/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.LoewyLength

/-! # T100035: semisimple ↔ left Loewy length 1

`T100035` (semisimple ↔ left Loewy length 1, `[Nontrivial R]`), `T100035_2` (¬P177.left ↔ left
Loewy length ⊤), `_op` mirrors.
-/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is semisimple `<==>` has Loewy length 1 on the left."*

`DIM_000007` (Loewy length) is formalized as `loewyLengthLeft`
    (`DartLean/Slop/Socle/LoewyLength.lean`):
the left Loewy series `M₀ = 0`, `M_{α+1}/M_α = Soc(R/M_α)`, unions at limits, and the length is
the least `α` with `M_α = R` (`⊤`, exported as `undefined`, if none). Length `1` says `Soc(R) = R`.

**Citation** (`T100035/CITE.yaml`): F. W. Anderson and K. R. Fuller, *Rings and Categories of
Modules*, 2nd ed., GTM 13, Springer (1992) (DaRT `PUB_000022`): §9, p. 118, "Clearly, M is
semisimple iff M = Soc M", together with the Remark on p. 169 / Proposition 15.16 ("the semisimple
rings are precisely the artinian semiprimitive rings", which is DaRT's definition of
`PROP_000005`).

**Hypotheses.** `[Nontrivial R]` is added (free: DaRT assumes nontrivial rings); the zero ring is
semisimple with Loewy length `0`. The hypothesis-free statement is `loewyLengthLeft_eq_one_iff`:
`loewyLengthLeft R = 1 ↔ IsSemisimpleRing R ∧ Nontrivial R`. The theorem is already an `↔`. -/
@[dart_ring_theorem]
theorem T100035 [Nontrivial R] : P5 R ↔ loewyLengthLeft R = 1 := by
  rw [loewyLengthLeft_eq_one_iff]
  exact ⟨fun h => ⟨h, ‹_›⟩, And.left⟩

/-- The right-handed mirror of `T100035` that DaRT's `compile_rules` generates from
`symmetric: false`: *"ring is semisimple `<==>` has Loewy length 1 on the right."* Sound because
`P5` is a `SymmetricRingProperty`. -/
theorem T100035_op [Nontrivial R] : P5 R ↔ loewyLengthRight R = 1 := by
  rw [loewyLengthRight_eq_one_iff]
  exact ⟨fun h => ⟨h, ‹_›⟩, And.left⟩

/-- *"ring is not semi-Artinian on the left `<==>` has Loewy length undefined on the left"* —
row 2 of **T100035** (`T100035/LOG_2.yaml`):

```
concs: ring_dim_deduced("undefined",2,7)
hyps:  ring_deduced("lacks",2,177)
```

The length is `⊤` (undefined) exactly when the Loewy series never reaches `R`. If some
nonzero quotient `R ⧸ N` has zero socle, the series stays inside `N` forever; conversely if every
nonzero quotient has a minimal submodule (`P177.left`), the series strictly increases until it
reaches `R`, and it must stop because `Ordinal.{u}` does not inject into the ideals of `R`
(`loewyLength_ne_top_iff`).

**Citation** (`T100035/CITE_2.yaml`): V. P. Camillo and K. R. Fuller, *On Loewy length of rings*,
Pacific J. Math. 53 (1974), 347–354, p. 347: "A ring R is easily seen to be a right Loewy ring
[`R_R = S_α` for some ordinal `α`] if and only if each of its right modules has a nontrivial
(hence, essential) socle" (with "Nastasescu and Popescu use the term 'semi-artinian' to denote
such a ring").

**Hypotheses.** None; holds for every ring, including the zero ring. Already an `↔`. -/
@[dart_ring_theorem]
theorem T100035_2 : ¬ P177.left R ↔ loewyLengthLeft R = ⊤ :=
  loewyLengthLeft_eq_top_iff.symm

/-- The right-handed mirror of `T100035_2`: *"ring is not semi-Artinian on the right `<==>` has
Loewy length undefined on the right"* — `T100035_2` applied to `Rᵐᵒᵖ`. -/
theorem T100035_2_op : ¬ P177.right R ↔ loewyLengthRight R = ⊤ :=
  T100035_2 (R := Rᵐᵒᵖ)

end DartLean
