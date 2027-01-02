/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Stack.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.CohDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.Column

/-!
# Amplified bundles and their column charts

An amplification of A over X is the case of `W.total` on
a column frame on X with the same bundle A on each column.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

/-- The total of the column stack with the bundle `A` on every column. -/
def amp {X : W.G.Ob} (p : X.Col) (A : W.C.Ob) : W.C.Ob :=
  W.total p.stack (fun _ => A)

/-- The chart on the column shell given by degrees of the amplifications of `A`. -/
def ampChart (X : W.G.Ob) (A : W.C.Ob) : Chart X.columnShell ℝ where
  D p := W.D (W.amp p A)

end OAI.NumberTheory.BSD.RADCOM.Coh
