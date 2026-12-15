/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ProjectionFromFiniteTests
public import LeanPool.C149.C149FiniteTableTestsFromCH
public import LeanPool.C149.C149CHRealLifting

/-! Genuine one-coordinate real projection closure for finite Boolean rational
polynomial formulas. The concrete CH root-insertion theorem and terminating
symbolic finite-test induction are proved dependencies, not public premises.
The output uses exactly the original quantifier-free syntax. -/

@[expose] public section



noncomputable section

namespace C149.CohenHormander

open C149.RealPolynomialMatrixEncoding

theorem finite_table_tests (σ : Type*) : FiniteTableTests σ :=
  finite_table_tests_of_ch_kernel chLifting σ

/-- Eliminating one actual real coordinate yields a genuine finite Boolean
rational-polynomial formula. No semialgebraic/projection or optimizer premise
is present. The theorem also holds when the retained coordinate type is infinite,
since each input polynomial/formula has finite syntax. -/
theorem project_exists {σ : Type*} (f : Formula (σ ⊕ Unit)) :
    ∃ g : Formula σ, ∀ x : σ → ℝ,
      g.Holds x ↔ ∃ t : ℝ, f.Holds (Sum.elim x (fun _ => t)) :=
  projection_of_finite_table_tests (finite_table_tests σ) f

theorem isRationalSemialgebraic_project {σ : Type*} (f : Formula (σ ⊕ Unit)) :
    IsRationalSemialgebraic
      {x : σ → ℝ | ∃ t : ℝ, f.Holds (Sum.elim x (fun _ => t))} := by
  obtain ⟨g, hg⟩ := project_exists f
  exact ⟨g, fun x => (hg x).symm⟩


end C149.CohenHormander
