/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialFormulaSigns
public import LeanPool.C149.C149FiniteTableTests

/-! Final semantic/syntactic assembly. The finite-test theorem is an explicit
premise until the symbolic CH induction and concrete real lifting kernel are
both discharged; this module does not claim unconditional projection closure. -/

@[expose] public section



noncomputable section

namespace C149.CohenHormander

open C149.RealPolynomialMatrixEncoding
open C149.FiniteSignSynthesis C149.PolynomialFormulaSigns
open C149.PolynomialSignTable

/-- A genuine one-coordinate real projection theorem, with its sole missing
uniform finite-test dependency exposed as an explicit theorem argument. -/
theorem projection_of_finite_table_tests {σ : Type*}
    (hTests : FiniteTableTests σ) (f : Formula (σ ⊕ Unit)) :
    ∃ g : Formula σ, ∀ x : σ → ℝ,
      g.Holds x ↔ ∃ t : ℝ, f.Holds (Sum.elim x (fun _ => t)) := by
  rcases hTests ((atoms f).map splitVar) with ⟨tests, htests⟩
  let p : Fin tests.length → C149.RealPolynomialMatrixEncoding.Poly σ := tests.get
  apply exists_formula_of_finite_sign_invariance p
    (fun x => ∃ t : ℝ, f.Holds (Sum.elim x (fun _ => t)))
  intro x y hxy
  have ht : ∀ a ∈ tests,
      SignType.sign (parameterEval x a) = SignType.sign (parameterEval y a) := by
    intro a ha
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    simpa only [parameterEval, peval, p, hi] using hxy i
  have hs : SameTable (specializedAtoms f x) (specializedAtoms f y) := by
    simpa only [specializedAtoms, List.map_map, Function.comp_def,
      parameterEval, peval] using htests x y ht
  exact exists_holds_iff_of_row_transfer f x y
    (fun t => hs.row_transfer t) (fun u => hs.symm.row_transfer u)


end C149.CohenHormander
