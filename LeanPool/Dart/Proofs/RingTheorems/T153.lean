/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P97.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def

/-! # Database of Ring Theory logic entry 000153 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000153`: a ring with **left** T-nilpotent Jacobson radical has
nil Jacobson radical.

The argument is the constant-sequence specialization of T-nilpotence: given `x ∈ Ring.jacobson R`,
feed `P97` the constant sequence `fun _ => x`. T-nilpotence produces an `n` with
`(List.ofFn (fun _ : Fin (n + 1) => x)).prod = 0`, and that product is literally `x ^ (n + 1)`
(`List.ofFn_const` rewrites the list to `List.replicate (n + 1) x`, and `List.prod_replicate`
turns its product into a power), so `x` is nilpotent. Note the direction in which the products are
taken is irrelevant here, since all the factors are equal. -/
theorem T153_of_left (h : P97.left R) : P22 R := by
  dsimp [P97, P22] at h ⊢
  intro x hx
  obtain ⟨n, hn⟩ := h (fun _ => x) (fun _ => hx)
  exact ⟨n + 1, by simpa [List.ofFn_const, List.prod_replicate, pow_succ'] using hn⟩

/-- DART `LOG_000153`: *"ring is T-nilpotent radical on the left or right ===> ring is nil
radical."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000097` (T-nilpotent radical) — not the `L&R`
conjunction and not a bare two-sided property. `PROP_000097` is `symmetric: false` in DART (left
and right T-nilpotence of the radical are the two sides of the Bass left/right-perfect dichotomy),
so `P97` is a plain `RingProperty` and the hypothesis is spelled `P97.left R ∨ P97.right R`.

The conclusion `PROP_000022` (nil radical) *is* symmetric — `P22 : SymmetricRingProperty` — which
is what lets the disjunction collapse: the left branch is `T153_of_left`, and the right branch is
`T153_of_left` instantiated at `Rᵐᵒᵖ` (`P97.right R` is by definition `P97.left Rᵐᵒᵖ`),
    transported
back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T153 : P97.left R ∨ P97.right R → P22 R := by
  rintro (h | h)
  · exact T153_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P22).mpr (T153_of_left (R := Rᵐᵒᵖ) h)

end DartLean
