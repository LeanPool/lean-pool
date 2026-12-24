/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.SpechtChar
public import Mathlib.Data.Matrix.Basic

/-!
# Normalized immanant

Public definition file used by the headline theorem statements in `Lieb/Frozen/`.

See Section 1.1 and Section 6.1 of `paper/paper.tex`.
-/

@[expose] public section

namespace Lieb

/-- The normalized immanant
`I_p(A) = (χ^p(1))⁻¹ * ∑ σ : Equiv.Perm (Fin n), χ^p(σ) * ∏ i, A i (σ i)`. -/
noncomputable def normImmanant {n : ℕ} (p : Nat.Partition n)
    (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (spechtChar p 1)⁻¹ * ∑ σ : Equiv.Perm (Fin n), spechtChar p σ * ∏ i : Fin n, A i (σ i)

end Lieb
