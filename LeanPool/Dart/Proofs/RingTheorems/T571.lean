/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def

/-! # Database of Ring Theory logic entry 000571 -/

@[expose] public section

namespace DartLean

/-- The left-handed half of `LOG_000571`: a simple ring is left nonsingular.

The left singular ideal `Z(_R R) = {x | l(x) is essential}` is a two-sided ideal
(`singularIdeal`, in `DartLean/Slop/Annihilators/Singular.lean`); if it were nonzero it would
    contain `1` by
simplicity, but `l(1) = 0` is not essential in a nonzero ring, and `IsSimpleRing R` forces
`Nontrivial R`. -/
theorem T571_left {R : Type*} [Ring R] : P3 R → P73.left R := by
  dsimp [P3, P73]
  intro hsimple x hx
  by_contra hx0
  have h1 : (1 : R) ∈ singularIdeal R :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hx0 (mem_singularIdeal.mpr hx)
  refine mem_singularIdeal.mp h1 ⊤ (by simp) ?_
  simp [Submodule.eq_bot_iff]

variable {R : Type*} [Ring R]

/-- DART `LOG_000571`: "ring is simple ===> ring is nonsingular on the left and right".

The conclusion carries side code 1 ("left and right"), so it is a genuine conjunction of
`P73.left R` and `P73.right R` (`= P73.left Rᵐᵒᵖ`). Only one direction has to be proved:
`T571_left` is stated for an arbitrary ring, and `P3` is symmetric, so the right-handed half is
`T571_left` instantiated at `Rᵐᵒᵖ`.

Real content, and a classical fact (Lam, *Lectures on Modules and Rings* §7): the singular ideal
of a simple ring vanishes. See `T571_left` for the argument; the two-sidedness of the singular
ideal — the only real work — is `singularIdeal`, which needs that essentiality is stable under
binary intersections and under preimages along linear maps (`essential_inf`, `essential_comap`).

Note that the zero ring, which breaks `T156`, is not an issue here: `IsSimpleRing` already
implies `Nontrivial`. -/
@[dart_ring_theorem]
theorem T571 : P3 R → P73.left R ∧ P73.right R :=
  fun h => ⟨T571_left h, T571_left (P3.symmetric h)⟩

end DartLean
