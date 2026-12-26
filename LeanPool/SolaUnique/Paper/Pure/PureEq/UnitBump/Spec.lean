/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Existence of a unit bump (`eq:pure-eq#unit-bump`)

Every nonempty open set `Ω ⊆ ℝⁿ` carries a unit bump `η₀` in the sense of
`PLaplace.Paper.IsUnitBump`: smooth, compactly supported in `Ω`, nonnegative, with
`∫_Ω η₀ = 1`. The proof takes a ball `B(c, ε) ⊆ Ω`, a `ContDiffBump` at `c` with outer radius
`ε / 2`, and normalizes it with `ContDiffBump.normed` against Lebesgue measure; its closed
support `closedBall c (ε / 2)` lies in `Ω`, so the integral over `Ω` is the integral over the
whole space, which is `1`. The case `n = 0` needs no separate treatment.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `eq:pure-eq#unit-bump`: a nonempty open set carries a unit bump, so that the source's
"fixed `η₀`" can be fixed. -/
theorem exists_isUnitBump {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : (Ω : Set (Fin n → ℝ)).Nonempty) : ∃ η₀ : (Fin n → ℝ) → ℝ, IsUnitBump Ω η₀ := by
  obtain ⟨c, hc⟩ := hΩ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen c hc
  let f : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport (f.normed volume) ⊆ (Ω : Set (Fin n → ℝ)) := by
    rw [f.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, hsupp,
    f.nonneg_normed, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)))]
  exact f.integral_normed

end PLaplace.Paper

end
