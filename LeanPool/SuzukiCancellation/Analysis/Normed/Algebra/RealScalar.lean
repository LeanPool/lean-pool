/-
Copyright (c) 2026 Foresight Quantum. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Foresight Quantum
-/

/- Modified for Lean Pool: updated module paths and consolidated proofs. -/

module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.RCLike.Basic

/-!
# Real scalars on a complete normed `ℚ`-algebra

A complete normed ring `𝔸` with a `NormedAlgebra ℚ 𝔸` structure carries a `NormedAlgebra ℝ 𝔸`
structure, and that structure is unique.

The structure itself is Mathlib's `normedAlgebraReal`, obtained by extending the continuous ring
homomorphism `algebraMap ℚ 𝔸` along the dense inclusion `ℚ → ℝ`.

## Main results

* `realNormedAlgebraUnique` — that structure is unique.

Use `open scoped RealScalar` to synthesize the canonical real structure from the rational
structure and completeness. This opt-in instance has low priority, so an existing real
structure is preferred. Statements elaborated with the canonical structure use its scalar
action; when applying them with another real structure, use `Subsingleton.elim` to identify
the two structures first.

-/

@[expose] public noncomputable section

variable (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸]

namespace RealScalar

attribute [scoped instance 100] normedAlgebraReal

end RealScalar

/-- A complete normed `ℚ`-algebra carries a unique `NormedAlgebra ℝ` structure. -/
@[instance_reducible]
noncomputable def realNormedAlgebraUnique [CompleteSpace 𝔸] :
    Unique (NormedAlgebra ℝ 𝔸) where
  default := normedAlgebraReal 𝔸
  uniq _ := Subsingleton.elim _ _

namespace RealScalar

attribute [scoped instance] realNormedAlgebraUnique

end RealScalar
