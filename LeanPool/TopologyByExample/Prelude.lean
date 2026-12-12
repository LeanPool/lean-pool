/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Unique
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Defs
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Bases
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Order.T5
public import Mathlib.Topology.Path
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.LinearUpperLowerSetTopology
public import Mathlib.Topology.Separation.NotNormal
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Mathlib.Topology.UnitInterval

/-!
# Targeted Mathlib prelude for generated checks and certificates

Re-exports the Mathlib topology, order, set-theory, and tactic modules referenced by
`content/` and the generated verification modules, avoiding the ~7,000-module umbrella
`import Mathlib` (and its unrelated algebraic/number-theoretic typeclass instances).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/
