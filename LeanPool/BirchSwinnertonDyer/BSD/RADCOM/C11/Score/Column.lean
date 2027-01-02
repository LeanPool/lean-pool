/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.SheetDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.Column

/-!
# Column labels

* `S.label`: direct sum of labels, i.e. projector on each measurable set
  formed by direct sum via the stack S.
* `L.column`: specialization to a column frame.
* `L.cols`: specialization to copies.
* `L.Integral`: integrality of all projectors in a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} [C.Length] [C.Ranked]
variable {α : Type*} [MeasurableSpace α] [Nonempty α]

/-- The label on the total object of a stack, acting on each summand by its own label. -/
def Sheet.Stack.label {ι : Type} [Finite ι] (S : C.Stack ι)
    (L : ∀ i, Label (S.part i).End α) : Label S.total.End α :=
  Label.pick (fun J => ∀ i, (L i).Intertwines J (S.inc i))
    (fun _ => inferInstance)

namespace Label

variable {X : C.Ob} (L : Label X.End α)

/-- The label induced on the column object by copying `L` to every column. -/
def column (A : X.Col) : Label A.total.End α :=
  A.stack.label (fun _ => L.rehost _)

/-- The label induced on the columns indexed by `ι`. -/
def cols (ι : Type) [Finite ι] : Label (X.cols ι).End α :=
  L.column (X.colsCol ι)

/-- Every projector of the label is integral at the frame `A` for the chart `c`. -/
def Integral {S : Shell C} (c : Chart S ℝ) (A : S.F) : Prop :=
  ∀ E, c.Integral A A (L.proj E)

end Label
end OAI.NumberTheory.BSD.RADCOM
