/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.BoxProfile

/-!
# Phase separator property
-/

open Filter Set
open scoped Topology

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

variable {G : QGroup}

/-- Sectors over compact `F` in open `U` can, on thin boxes, be separated by a lsc profile of charge
`O(nuLo * h^2)`. -/
def Separates (charge : Box → Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ B : Box, B.ell = ℓ →
        ∃ P : Profile G, P.Lsc ∧ B.sector F ≤ P ∧ P ≤ B.sector U ∧
          charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)

end OAI.NumberTheory.BSD.RADCOM
