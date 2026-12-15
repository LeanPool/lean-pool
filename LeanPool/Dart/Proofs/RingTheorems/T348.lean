/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P140.Def

/-! # Database of Ring Theory logic entry 000348 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000348`: *"ring is Nagata `<==>` ring is Noetherian on the left and right AND
ring is universally Japanese."*

`P64` (Noetherian) is a plain `RingProperty`, and DART's side code on it here is 1 ("on the
left and right"), formalized in this repo as `P64.left R ∧ P64.right R`.  `P140` (Nagata) and
`P139` (universally Japanese) are `SymmetricRingProperty`s built with `ofCommRingProperty`.

**Proof.** This is definitional unfolding plus commutativity.  `P140` is *defined* as
`ofCommRingProperty (fun R ↦ P139 R ∧ P64.left R)`, so the content is entirely in reconciling
the one-sided `P64.left` of that definition with DART's two-sided `P64.left ∧ P64.right`:

* forwards, the commutativity carried by `P140`'s `ofCommRingProperty` wrapper gives
  `P64.right R` from `P64.left R` via `RingProperty.right_of_isMulCommutative`;
* backwards, the needed commutativity is recovered from `P139 R` itself (which is likewise an
  `ofCommRingProperty` property), and the right-Noetherian half of the hypothesis is discarded.

So the two-sided Noetherian condition in DART's statement is redundant: for a commutative ring
left- and right-Noetherian agree. -/
@[dart_ring_theorem]
theorem T348 : P140 R ↔ (P64.left R ∧ P64.right R) ∧ P139 R := by
  dsimp [P140, P139]
  constructor
  · rintro ⟨hcomm, hJ, hn⟩
    exact ⟨⟨hn, RingProperty.right_of_isMulCommutative hcomm hn⟩, hJ⟩
  · rintro ⟨⟨hn, -⟩, hJ⟩
    obtain ⟨hcomm, -⟩ := id hJ
    exact ⟨hcomm, hJ, hn⟩

end DartLean
