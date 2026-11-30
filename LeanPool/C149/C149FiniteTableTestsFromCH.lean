/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FiniteTableTestInduction
public import LeanPool.C149.C149FiniteTableTests

/-! Rational-parameter specialization of the complete finite sign-test induction.
The concrete CH lifting theorem remains an explicit theorem argument. -/

@[expose] public section

noncomputable section
namespace C149.CohenHormander
open Polynomial C149.PolynomialSignTable C149.SymbolicDegreeBranches

/-- Uniform finite rational polynomial tests for the entire ordered sign table.
The theorem includes all identically-zero and degree-dropping specializations
and requires no finiteness assumption on the parameter variable type. -/
theorem finite_table_tests_of_ch_kernel (hLift : CHLifting) (σ : Type*) :
    FiniteTableTests σ := by
  intro ps
  obtain ⟨tests, ht⟩ := hasFiniteTests_of_ch_kernel hLift ps
  exact ⟨tests, fun x y hs => ht (parameterEval x) (parameterEval y) hs⟩

end C149.CohenHormander
