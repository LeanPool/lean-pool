/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complex projective space `ℂℙ^(N-1)`

`CPN N` abbreviates `ℙ ℂ (EuclideanSpace ℂ (Fin N))`, and it is nonempty for `N ≥ 1`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace BornVolume

variable {N : ℕ} [NeZero N]

/-- `ℂℙ^{N-1}`. -/
abbrev CPN (N : ℕ) := ℙ ℂ (EuclideanSpace ℂ (Fin N))

/-- `ℂℙ^{N-1}` is nonempty for `N ≥ 1`. -/
instance instNonemptyCPN : Nonempty (CPN N) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have : Nontrivial (EuclideanSpace ℂ (Fin N)) := inferInstance
  infer_instance

end BornVolume
