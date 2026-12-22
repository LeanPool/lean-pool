/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Basic
public import LeanPool.LiYau.DirichletForms.Forms.Closed

/-!
# Symmetric Dirichlet forms on real L²

Normal contractions use mathlib's composition on Lp, not pointwise choices of
representatives. We take normal-contraction stability as the Markov axiom.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory

/-- A real-valued normal contraction. -/
structure NormalContraction where
  /-- The real function underlying a normal contraction. -/
  toFun : ℝ → ℝ
  map_zero : toFun 0 = 0
  lipschitz : LipschitzWith 1 toFun

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Action of a normal contraction on real L². -/
noncomputable def NormalContraction.onL2 (φ : NormalContraction)
    (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  φ.lipschitz.compLp φ.map_zero u

/-- The normal-contraction property of a form. -/
def SymmetricForm.IsMarkovian (E : SymmetricForm (Lp ℝ 2 μ)) : Prop :=
  ∀ (φ : NormalContraction) (u : E.domain),
    ∃ v : E.domain, (v : Lp ℝ 2 μ) = φ.onL2 μ (u : Lp ℝ 2 μ) ∧
      E.energy v ≤ E.energy u

/-- A densely defined closed nonnegative symmetric Markovian form on real L². -/
structure SymmetricDirichletForm where
  /-- The nonnegative symmetric bilinear form underlying the Dirichlet form. -/
  toForm : SymmetricForm (Lp ℝ 2 μ)
  dense_domain : toForm.HasDenseDomain
  closed : toForm.IsClosed
  markovian : SymmetricForm.IsMarkovian μ toForm

end DirichletForms
