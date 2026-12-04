/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T10
public import LeanPool.Dart.Proofs.RingTheorems.T253

/-! # Database of Ring Theory logic entry 000275 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000275`: "ring is Noetherian on the right AND ring is semiprime `===>` ring is
nonsingular on the right".

`P64` (Noetherian) and `P73` (nonsingular) are plain `RingProperty`s carrying DART side code `3`
("on the right"), i.e. `.right` per this repo's convention; `P11` (semiprime) is a
`SymmetricRingProperty` (side code `0`).

**Chain.** `T10` (`LOG_000010`) gives right-Noetherian `⟹` right-Goldie (`P86.right`), by
instantiating the left-handed statement `P64.left → P86.left` at `Rᵐᵒᵖ`. `T253`
(`LOG_000253`) identifies, given semiprimeness, right-Goldie with "finite right uniform dimension
AND right nonsingular"; its `.mpr` direction, fed the right-Goldie fact just obtained and the
semiprime hypothesis, hands back right nonsingularity directly. -/
@[dart_ring_theorem]
theorem T275 : P64.right R ∧ P11 R → P73.right R := by
  rintro ⟨h64, h11⟩
  have h86 : P86.right R := T10 (R := Rᵐᵒᵖ) h64
  obtain ⟨-, h73, -⟩ := T253.mpr ⟨h86, h11⟩
  exact h73

end DartLean
