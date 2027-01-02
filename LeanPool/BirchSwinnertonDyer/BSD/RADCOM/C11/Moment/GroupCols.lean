/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Grid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Matrix.SelDefs

/-! Group sigma-indexed columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} (W : C.Ob) {ι : Type*} [Finite ι]
variable (J : ι → Type*) [∀ i, Finite (J i)]

/-- The column stack over a sigma type grouped by its first component. -/
def groupCols : C.Stack ι :=
  (W.colsStack (Sigma J)).groupSigma (fun i => W.colsStack (J i)) (fun _ _ => rfl)

@[simp, wt] theorem groupCols_part (i) : (W.groupCols J).part i = W.cols (J i) := rfl

@[simp, wt] theorem groupCols_total : (W.groupCols J).total = W.cols (Sigma J) := rfl

theorem sigma_groupCols :
    (W.groupCols J).sigma (fun i => W.colsStack (J i)) (fun _ => rfl) =
      W.colsStack (Sigma J) :=
  Stack.sigma_groupSigma ..

theorem groupCols_inc (i) :
    (W.groupCols J).inc i = W.scatter (@Sigma.mk _ J i) :=
  Stack.groupSigma_inc ..

theorem groupCols_pr (i) :
    (W.groupCols J).pr i = W.sel (@Sigma.mk _ J i) :=
  Stack.groupSigma_pr ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
