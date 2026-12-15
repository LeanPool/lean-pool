/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.DeriveFintype
public import LeanPool.C149.C149ActualGraphComplete

/-! The semialgebraic graph and algebraic values of the prescribed-spectrum profile. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149Pilot.Algebraic

open C149 C149.PolynomialCoordinates C149.PhysicalDomainFormula

/-- The actual global physical-domain optimum graph is rational semialgebraic
on all public real assignments in arbitrary finite positive dimension. -/
theorem graph_isRationalSemialgebraic {H : Type} [Fintype H]
    [DecidableEq H] [Nonempty H] :
    RealPolynomialMatrixEncoding.IsRationalSemialgebraic
      {x : Public H → ℝ | Valid (decodePublic x) ∧
        (decodePublic x).output=GeneralRateProfile.profile (decodePublic x).tau
          (decodePublic x).c (decodePublic x).alpha (decodePublic x).beta
          (decodePublic x).xi} := by
  exact C149.ActualGraphComplete.graph_isRationalSemialgebraic

/-- Actual native profile values are algebraic for algebraic helper entries
and controls on the source faithful trace-one physical domain. The output
coordinate is internal and fixed to zero; no output algebraicity or optimizer
witness is assumed. -/
theorem profile_isAlgebraic {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ)
    (htau : tau.PosDef) (htrace : Matrix.trace tau = 1)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi)
    (htau_re : ∀ i j, IsAlgebraic ℚ (tau i j).re)
    (htau_im : ∀ i j, IsAlgebraic ℚ (tau i j).im)
    (hc_alg : IsAlgebraic ℚ c) (ha_alg : IsAlgebraic ℚ alpha)
    (hb_alg : IsAlgebraic ℚ beta) (hxi_alg : IsAlgebraic ℚ xi) :
    IsAlgebraic ℚ (GeneralRateProfile.profile tau c alpha beta xi) := by
  exact C149.ActualGraphComplete.profile_isAlgebraic tau c alpha beta xi htau htrace hc hc1
    ha hab hxi htau_re htau_im hc_alg ha_alg hb_alg hxi_alg

end C149Pilot.Algebraic
