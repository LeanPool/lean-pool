/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def

/-! # Database of Ring Theory logic entry 000077 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000077` (`variety = 1`, `app = "ring"`, `active = true`):
"ring is quasi-Frobenius **<==>** ring is Noetherian on the right **AND** ring is self-injective
on the right".

Raw DART: `hyps = ring_deduced("has", 0, 19)`,
`concs = ring_deduced("has", 3, 64) AND ring_deduced("has", 3, 80)`.
Side code `0` = unspecified/non-chiral (`PROP_000019` is flagged `symmetric` in DART), side code
`3` = **right**. So both conclusions are genuinely right-handed, and this is stated here faithfully
as `P64.right R ∧ P80.right R` (i.e. `IsNoetherianRing Rᵐᵒᵖ ∧ Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`) rather
than being silently flipped to the left.

## Where the content lives

This repo already *defines* `P19` (quasi-Frobenius) as the **left**-handed conjunction
`P64.left R ∧ P80.left R` (see `DartLean/Slop/RingProperties/P19/Def.lean`). Consequently:

* The left-handed reading of this rule, `T77_left` below, is `Iff.rfl` — it is exactly `P19`'s
  definition and carries no mathematical content; the proof itself is `Iff.rfl`.
* **All** of DART's content in `LOG_000077` is therefore the left/right *symmetry* of the
  quasi-Frobenius condition: "left Noetherian + left self-injective ↔ right Noetherian + right
  self-injective". That is the classical two-sidedness of QF rings (Lam, *Lectures on Modules and
  Rings*, §15, Thm. 15.9; Anderson–Fuller §25), and in this repo it is precisely the field
  `P19.symmetric`.

`P19.symmetric` is proved — Faith's theorem plus the Nakayama permutation in
`DartLean/Slop/Injectivity/NakayamaPermutation.lean`. -/
@[dart_ring_theorem]
theorem T77 : P19 R ↔ P64.right R ∧ P80.right R :=
  SymmetricRingProperty.symmetric_iff R P19

/-- The left-handed mirror of `LOG_000077`, which under this repo's definition of `P19` is a
definitional unfolding (`Iff.rfl`). DART also asserts this mirror,
via `PROP_000019`'s `symmetric` flag together with `ring_mirror`'s side mapping `2 ↔ 3`. -/
theorem T77_left : P19 R ↔ P64.left R ∧ P80.left R := Iff.rfl

end DartLean
