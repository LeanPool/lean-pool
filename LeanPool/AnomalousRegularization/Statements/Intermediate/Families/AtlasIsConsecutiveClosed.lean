/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.FamilyAtlas

/-! Consecutive-label closure of an atlas. -/

@[expose] public noncomputable section

open Homogenization

namespace AVRegularity

namespace ChartedFamily

variable {ι : Type*} {h : ι → Type*} [∀ i, NormedAddCommGroup (h i)] [∀ i, NormedSpace ℝ (h i)]
  {D : ℕ} {P : Type*} {Ctx : P → Type*}

namespace Atlas

variable {F : ChartedFamily ι h D P Ctx}

/-- Distinct pieces with consecutive or equal renewal labels whose outputs meet the window are
adjacent (pulse pieces of one chart block share a label and overlap in the quiet gaps). -/
def IsConsecutiveClosed (T : F.Atlas) (W : Set ℝ) : Prop :=
  ∀ p q, p ≠ q →
    ((F.piece q).label = (F.piece p).label + 1 ∨ (F.piece q).label = (F.piece p).label) →
    ((F.piece p).output ∩ (F.piece q).output ∩ W).Nonempty → T.adjacent p q

end Atlas

end ChartedFamily

end AVRegularity
