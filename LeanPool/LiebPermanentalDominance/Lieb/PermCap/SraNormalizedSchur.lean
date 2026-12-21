/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Instances.Matrix

/-!
# Haar probability measure on the unitary group, and dominance of Young diagrams

Infrastructure for the flag integral and Sra's monotonicity of
normalized Schur functions under dominance (Sra 2016, Theorem 2).

## Main definitions

* `Lieb.unitaryHaar d`: the normalized Haar measure on `Matrix.unitaryGroup (Fin d) ℂ`.
* `Lieb.Dominates ν μ`: `ν` dominates `μ`, that is `|ν| = |μ|` and every partial row sum of `ν`
  is at least that of `μ`.

## Main results

* `Lieb.isCompact_unitaryGroup` and the instance `CompactSpace (Matrix.unitaryGroup (Fin d) ℂ)`.
* `Lieb.unitaryHaar_univ`: `unitaryHaar d` is a probability measure (also as an instance).
-/

public section

namespace Lieb

open MeasureTheory

/-- The unitary group of `Fin d × Fin d` complex matrices is a compact subset of the matrices:
it is closed and lies in the product of closed unit balls. -/
theorem isCompact_unitaryGroup (d : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ)) fun U hU => ?_
  simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
  exact fun i j => entry_norm_bound_of_unitary hU i j

instance compactSpace_unitaryGroup (d : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup d)

/-- The normalized Haar measure on the compact group `U(d)`: the Haar measure that gives the
whole group mass `1`. -/
noncomputable def unitaryHaar (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.haarMeasure ⊤

theorem unitaryHaar_univ (d : ℕ) : unitaryHaar d Set.univ = 1 := by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.unitaryGroup (Fin d) ℂ)))
  simpa [unitaryHaar] using this

instance isProbabilityMeasure_unitaryHaar (d : ℕ) : IsProbabilityMeasure (unitaryHaar d) :=
  ⟨unitaryHaar_univ d⟩

instance isHaarMeasure_unitaryHaar (d : ℕ) : (unitaryHaar d).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- Dominance order on Young diagrams: `ν` dominates `μ` when they have the same size and every
partial row sum of `ν` is at least the corresponding partial row sum of `μ`. -/
def Dominates (ν μ : YoungDiagram) : Prop :=
  ν.card = μ.card ∧ ∀ k : ℕ, ∑ i ∈ Finset.range k, μ.rowLen i ≤ ∑ i ∈ Finset.range k, ν.rowLen i

theorem Dominates.refl (μ : YoungDiagram) : Dominates μ μ :=
  ⟨rfl, fun _ => le_rfl⟩

theorem Dominates.trans {ν μ ρ : YoungDiagram} (h₁ : Dominates ν μ) (h₂ : Dominates μ ρ) :
    Dominates ν ρ :=
  ⟨h₁.1.trans h₂.1, fun k => (h₂.2 k).trans (h₁.2 k)⟩

end Lieb
