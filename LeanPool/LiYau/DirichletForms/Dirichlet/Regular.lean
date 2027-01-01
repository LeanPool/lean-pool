/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.LiYau.DirichletForms.Dirichlet.Basic
public import LeanPool.LiYau.DirichletForms.Forms.Complete

/-!
# Regular symmetric Dirichlet forms

Regularity uses the compactly supported continuous representatives of
form-domain elements. Its two density conditions concern different spaces.
The classical setting is a locally compact separable metric space with a
full-support Radon measure; the predicates themselves need only the indicated
structures.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable (μ : Measure X)

/-- An energy-space element has a specified compactly supported continuous
representative, up to equality almost everywhere. -/
def SymmetricForm.RepresentsCc (E : SymmetricForm (Lp ℝ 2 μ))
    (u : E.EnergySpace) (f : C_c(X, ℝ)) : Prop :=
  ∀ᵐ x ∂μ, (E.toDomain u : Lp ℝ 2 μ) x = f x

/-- The copy of the common core in the energy space. -/
def SymmetricForm.energyCcCore (E : SymmetricForm (Lp ℝ 2 μ)) :
    Set E.EnergySpace :=
  {u | ∃ f : C_c(X, ℝ), E.RepresentsCc μ u f}

/-- The copy of the common core in the space of continuous functions. -/
def SymmetricForm.continuousCcCore (E : SymmetricForm (Lp ℝ 2 μ)) :
    Set (C_c(X, ℝ)) :=
  {f | ∃ u : E.EnergySpace, E.RepresentsCc μ u f}

/-- The common core is dense in the energy norm. -/
def SymmetricForm.IsEnergyCoreDense (E : SymmetricForm (Lp ℝ 2 μ)) : Prop :=
  Dense (E.energyCcCore μ)

/-- The common core uniformly approximates every compactly supported
continuous function. The epsilon formulation avoids choosing a second
norm instance on the continuous-map type. -/
def SymmetricForm.IsUniformCoreDense (E : SymmetricForm (Lp ℝ 2 μ)) : Prop :=
  ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε →
    ∃ g : C_c(X, ℝ), g ∈ E.continuousCcCore μ ∧
      ∀ x : X, |g x - f x| < ε

/-- Regularity: the common core is dense in both required senses. -/
def SymmetricForm.IsRegular (E : SymmetricForm (Lp ℝ 2 μ)) : Prop :=
  E.IsEnergyCoreDense μ ∧ E.IsUniformCoreDense μ

/-- A regular Dirichlet form is a symmetric Dirichlet form whose common
compactly supported continuous core satisfies the two density conditions. -/
structure RegularSymmetricDirichletForm extends SymmetricDirichletForm μ where
  regular : toForm.IsRegular μ

omit [TopologicalSpace X] in
/-- Every symmetric Dirichlet form has a Hilbert energy space. -/
theorem SymmetricDirichletForm.completeEnergySpace
    (D : SymmetricDirichletForm μ) :
    CompleteSpace D.toForm.EnergySpace :=
  D.toForm.completeEnergySpace D.closed

end DirichletForms
