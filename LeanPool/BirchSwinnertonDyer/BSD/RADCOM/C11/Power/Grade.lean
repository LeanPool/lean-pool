/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.Chart
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Word

/-!
# Grading compatibility for word charts

`Words.Filters w f` says the letter filtration has regular endpoints.
`w.Grades f σ w'` asserts this and that on each word probe,
the new chart is the grading of the old via power filtration,
with shift `wordShift` (additive across letters).

Like `GradeLink`, these do not require letter-carrier equalities
definitionally. No ordering on grades is required.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet

variable {U γ : Type}

/-- Additive extension of grade shifts to words. -/
def wordShift (σ : U → γ → ℝ) {I : Type} [Fintype I]
    (p : I → U) (x : I → γ) : ℝ :=
  ∑ i, σ (p i) (x i)

variable {C : Sheet} [C.Tensor] [Finite γ] {W V : C.Ob}

/-- The filtration is a valid filtration of `W` with regular endpoints for every letter chart. -/
structure Words.Filters (w : Words W U) (f : C.Fil γ) : Prop where
  valid : f.Valid
  base : f.base = W
  filters (u) : (w.letter u).row.Filters f

/-- The words `w'` are the grading of `w` along power filtrations of `f` with shifts `σ`. -/
structure Words.Grades [C.Length] (w : Words W U) (f : C.Fil γ)
    (σ : U → γ → ℝ) (w' : Words V U) : Prop extends w.Filters f where
  gr : f.gr = V
  link {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) :
    Chart.GradeLink (f.power I) (w.chart p) (wordShift σ p) (w'.chart p)

end OAI.NumberTheory.BSD.RADCOM.C11
