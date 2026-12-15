/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T35
public import LeanPool.Dart.Proofs.RingTheorems.T132
public import LeanPool.Dart.Proofs.RingTheorems.T136

/-! # Database of Ring Theory logic entry 000277 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000277`: "ring is continuous on the left or right AND ring is semiprimitive
`===>` ring is von Neumann regular".

`P92` (continuous) carries DART side code `4` ("on the left or right"), spelled `.left R ∨
.right R`; `P6` (semiprimitive) and `P14` (von Neumann regular) are `SymmetricRingProperty`s
(side code `0`).

**Chain.** `T136` (`LOG_000136`, Utumi's theorem) gives continuous on the left or right `⟹`
semiregular (`P50`). `T132` (`LOG_000132`)'s forward direction unpacks semiregular into
"lift/rad AND top regular" (`P26 ∧ P31`); only the top-regular half (`P31`) is needed. `T35`
(`LOG_000035`)'s backward direction then combines top regularity with the given semiprimitive
hypothesis (`P6`) to conclude von Neumann regularity (`P14`). -/
@[dart_ring_theorem]
theorem T277 : (P92.left R ∨ P92.right R) ∧ P6 R → P14 R := by
  rintro ⟨hcont, h6⟩
  have h50 : P50 R := T136 hcont
  have h31 : P31 R := (T132.mp h50).2
  exact T35.mpr ⟨h6, h31⟩

end DartLean
