/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Admissible slice heights (`lem:slices#admissible-heights`)

A finite measure `ϑ₀` on the carrier `𝓜 = P.carrier Ω` gives positive mass to the coordinate
slices `{x | x 0 = t}` for at most countably many heights `t`; the remaining heights form a set
with countable complement, hence dense in `ℝ`. The slices are pairwise disjoint measurable sets
(preimages of points under the measurable map `x ↦ (x: Fin n → ℝ) 0`), so the countability is
`MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion`, and the density is
`Set.Countable.dense_compl` over `ℝ`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:slices#admissible-heights`: a finite measure on `𝓜` charges the
coordinate slices `{x₁ = t}` for at most countably many `t`; the other heights are dense. -/
theorem lem_slices.admissible_heights {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (ϑ₀ : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ϑ₀] :
    {t : ℝ | ϑ₀ {x | (x : Fin n → ℝ) 0 = t} ≠ 0}.Countable ∧
      Dense {t : ℝ | ϑ₀ {x | (x : Fin n → ℝ) 0 = t} = 0} := by
  have hmeas : Measurable fun x : ↥(P.carrier Ω) => (x : Fin n → ℝ) 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hcount : {t : ℝ | ϑ₀ {x | (x : Fin n → ℝ) 0 = t} ≠ 0}.Countable := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ϑ₀)
      (As := fun t : ℝ => {x : ↥(P.carrier Ω) | (x : Fin n → ℝ) 0 = t})
      (fun t => hmeas (measurableSet_singleton t))
      (fun s t hst => Set.disjoint_left.mpr fun x hs ht => hst (hs.symm.trans ht))
    simpa only [pos_iff_ne_zero] using h
  refine ⟨hcount, ?_⟩
  have hd := hcount.dense_compl ℝ
  simpa only [Set.compl_ofPred, ne_eq, not_not] using hd

end PLaplace.Paper

end
