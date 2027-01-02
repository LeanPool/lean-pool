/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.Data
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.SectorData

/-!
# The second-side ambient

Used in assembly, normally with an arithmetic system receiving it, and
a first-side diagram paired to it for transfer.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open OAI.NumberTheory.BSD.RADCOM.C04.Lift OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

/-- A second-side ambient: a ranked lattice with a good cost function and sector data. -/
structure Bay where
  /-- The underlying lattice. -/
  L : Type 1
  [rank : RankLat L]
  /-- The rank lattice structure on `L`. -/
  cost : L → ℝ≥0∞
  /-- The `ℝ≥0∞`-valued cost function on the lattice. -/
  good : GoodCost cost
  /-- The sector data on the lattice `L`. -/
  δ : SectorData L

namespace Bay
attribute [instance] rank

variable (B : Bay)

/-- Above a base cut with finite cost. -/
structure Over (b x : B.L) : Prop where
  /-- The sector data of the lattice. -/
  le : b ≤ x
  fin : B.cost x ≠ ⊤

/-- Cost, used when finite. -/
def fee (x : B.L) : ℝ := (B.cost x).toReal

lemma fee_nonneg (x : B.L) : 0 ≤ B.fee x := ENNReal.toReal_nonneg

end Bay
end OAI.NumberTheory.BSD.RADCOM.C04.FA
