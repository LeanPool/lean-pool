/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Almost-everywhere subsequences on an open set

This file proves `PLaplace.Testing.exists_seq_tendsto_ae`: if `w j → u` in measure for Lebesgue
measure restricted to an open set `Ω ⊆ ℝⁿ`, then some strictly increasing subsequence `w (σ j)`
converges to `u` almost everywhere on `Ω`. It is Mathlib's
`MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, specialized to `volume.restrict Ω`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

/-- Mathlib's `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae` for volume restricted to an
open `Ω`: convergence in measure gives a strictly increasing subsequence converging a.e. on `Ω`. -/
theorem exists_seq_tendsto_ae {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (w : ℕ → (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → ℝ)
    (hw : TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) w atTop u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => w (σ j) x) atTop (𝓝 (u x)) := by
  exact hw.exists_seq_tendsto_ae

end PLaplace.Testing

end
