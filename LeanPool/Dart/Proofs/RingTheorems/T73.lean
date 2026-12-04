/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.RingProperties.P106.Def

/-! # Database of Ring Theory logic entry 000073 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000073` (`variety = 0`, `app = "ring"`, `active = true`):
"ring is uniserial ring on the right **===>** ring is Ikeda-Nakayama on the right".

Raw DART: `hyps = ring_deduced("has", 3, 76)`, `concs = ring_deduced("has", 3, 106)` — side code
`3` = "on the right" on *both* sides, and DART records both properties as `symmetric = false`.

Both `P76` (uniserial: `∀ I J : Ideal R, I ≤ J ∨ J ≤ I`, Mathlib's *left*-ideal lattice) and
`P106` (Ikeda-Nakayama: the *right* annihilator of an intersection of two *left* ideals is the sum
of their right annihilators, the **left** IN-ring condition of Camillo–Nicholson–Yousif) follow
this repo's left-handed convention, so the rule relabels mechanically to `.left` on both.
This statement is the exact mirror of DART's sentence; DART's own right-handed reading is
`T73_right` below, obtained by instantiating at `Rᵐᵒᵖ`.

## Mathematical content

The standard textbook argument: if the left ideals `B`, `C` are comparable, say `B ≤ C`, then
`B ⊓ C = B`, so any `a` annihilated by `B ⊓ C` on the right is annihilated by `B`, and `a = a + 0`
exhibits it in `r.ann B + r.ann C`. (The reverse inclusion `r.ann B + r.ann C ⊆ r.ann (B ⊓ C)`
holds in *every* ring — `P106` is stated as an `↔`, so that direction is discharged too, by
`mul_add`.)

## Extra hypotheses

None. DART's rule holds for an arbitrary `Ring R` — no `Nontrivial` (both sides hold vacuously for
the zero ring), no commutativity, no chain conditions. -/
@[dart_ring_theorem]
theorem T73 : P76.left R → P106.left R := by
  dsimp [P76, P106, RingProperty.left]
  intro h B C a
  constructor
  · intro ha
    rcases h B C with hle | hle
    · exact ⟨a, 0, fun x hx => ha x (Submodule.mem_inf.mpr ⟨hx, hle hx⟩), by simp, by simp⟩
    · exact ⟨0, a, by simp, fun x hx => ha x (Submodule.mem_inf.mpr ⟨hle hx, hx⟩), by simp⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [Submodule.mem_inf] at hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- DART's own right-handed reading of `LOG_000073`: "right chain ring ⟹ right Ikeda-Nakayama
ring", i.e. `l.ann (B ⊓ C) = l.ann B + l.ann C` for right ideals `B`, `C`. It is `T73`
instantiated at `R := Rᵐᵒᵖ`, since `P.right S` is by definition `P.left Sᵐᵒᵖ`. -/
theorem T73_right : P76.right R → P106.right R := T73 (R := Rᵐᵒᵖ)

end DartLean
