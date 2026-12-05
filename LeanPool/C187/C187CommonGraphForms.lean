/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ReducedFormBilinData
public import LeanPool.C187.C187UniformPhysicalShift
import all LeanPool.C187.C187CompactWeakResolvent
import all LeanPool.C187.C187PhysicalWeakResolvent

/-! The common bounded physical graph forms at zero and unit coupling. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "FormGraph" => oscillatorHilbertGraph N M ωx ωy
local notation "State" => oscillatorHilbertState N M ωx ωy


/-- Exact continuous representation of a shifted physical graph form. -/
def IsShiftedPhysicalGraphForm (w : KatoPlane → ℝ) (g s : ℝ)
    (B : FormGraph →L[ℝ] FormGraph →L[ℝ] ℝ) : Prop :=
  IsCoercive B ∧ ∀ x y : FormGraph, B x y =
    physicalForm (N := N) (M := M) ωx ωy g w (State x) (State y) +
      s * ⟪State x, State y⟫_ℝ

/-- The continuous physical graph forms on the unit coupling interval
all use one positive mass shift. -/
theorem exists_common_physicalGraphForms {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) :
    ∃ s > (0 : ℝ), ∀ g : ℝ, |g| ≤ 1 →
      ∃ B : FormGraph →L[ℝ] FormGraph →L[ℝ] ℝ,
        IsShiftedPhysicalGraphForm (N := N) (M := M) (ωx := ωx) (ωy := ωy) w g s B := by
  have hUnitNonneg : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨s, hs, hShift⟩ :=
    @exists_uniform_physicalCoerciveShift N M w hrel ωx ωy 1 hUnitNonneg
  refine ⟨s, hs, fun g hg ↦ ?_⟩
  exact @exists_coercive_graphBilin_at_shift N M w hw hrel ωx ωy g s (hShift g hg)

end C187.PassB

end
