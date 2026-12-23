/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-!
# Ball masses under local vague convergence

Let `m j → μ` vaguely on an open set `D ⊆ ℝⁿ`, that is `∫ f ∂(m j) → ∫ f ∂μ` for every
`f ∈ C_c(D, ℝ)`, all measures locally finite, and let the closed Euclidean ball
`Bc(x, t) = {y | len (y - x) ≤ t}` lie in `D`. For the ambient extensions `·.map Subtype.val`:

* `PLaplace.ball_bounds_of_vague`: `μ(B(x, t)) ≤ liminf_j m j (B(x, t))` and
  `limsup_j m j (Bc(x, t)) ≤ μ(Bc(x, t))`;
* `PLaplace.tendsto_ball_of_vague`: if `μ` does not charge the sphere `{y | len (y - x) = t}`,
  then `m j (B(x, t)) → μ(B(x, t))`.

The closed ball is closed and bounded (each coordinate is bounded by the Euclidean length), hence
compact, and so is its preimage in the subtype `↥D`; the open ball has open preimage. The bounds
then come from the vague semicontinuity theorems on `↥D`, and the convergence from the
portmanteau squeeze `MeasureTheory.tendsto_measure_of_le_liminf_measure_of_limsup_measure_le`.
-/

public section

section OA1_helpers

namespace PLaplace

end PLaplace

end OA1_helpers

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported

namespace PLaplace

/-- For locally finite positive measures `m j → μ` vaguely on the open `D` and a closed Euclidean
ball `Bc(x, t) ⊆ D`, `t > 0`: `μ(B(x, t)) ≤ liminf m j (B(x, t))` and
`limsup m j (Bc(x, t)) ≤ μ(Bc(x, t))`, masses of the ambient extensions. -/
theorem ball_bounds_of_vague {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ))
    (m : ℕ → Measure D) (μ : Measure D) [∀ j, IsLocallyFiniteMeasure (m j)]
    [IsLocallyFiniteMeasure μ]
    (hm : ∀ f : C_c(D, ℝ), Tendsto (fun j => ∫ y, f y ∂(m j)) atTop (𝓝 (∫ y, f y ∂μ)))
    (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t)
    (hB : {y | len (y - x) ≤ t} ⊆ (D : Set (Fin n → ℝ))) :
    μ.map Subtype.val (euclidBall x t) ≤
        atTop.liminf (fun j => (m j).map Subtype.val (euclidBall x t)) ∧
      atTop.limsup (fun j => (m j).map Subtype.val {y | len (y - x) ≤ t}) ≤
        μ.map Subtype.val {y | len (y - x) ≤ t} := by
  -- the radius condition `0 < t` is not needed for these bounds
  have _hpos : 0 < t := ht
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  have hO : MeasurableSet (euclidBall x t : Set (Fin n → ℝ)) :=
    (euclidBall x t).isOpen.measurableSet
  have hC : MeasurableSet {y : Fin n → ℝ | len (y - x) ≤ t} :=
    (isClosed_le (PLaplace.continuous_len_sub x) continuous_const).measurableSet
  simp only [Measure.map_apply measurable_subtype_coe hO,
    Measure.map_apply measurable_subtype_coe hC]
  exact ⟨Radon.open_le_liminf_of_vague hm
      ((euclidBall x t).isOpen.preimage continuous_subtype_val),
    Radon.compact_limsup_of_vague hm (PLaplace.isCompact_preimage D x t hB)⟩

/-- Under the same local vague convergence, if the limit does not charge the sphere `S(x, t)`
then the masses of the open ball converge. -/
theorem tendsto_ball_of_vague {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ))
    (m : ℕ → Measure D) (μ : Measure D) [∀ j, IsLocallyFiniteMeasure (m j)]
    [IsLocallyFiniteMeasure μ]
    (hm : ∀ f : C_c(D, ℝ), Tendsto (fun j => ∫ y, f y ∂(m j)) atTop (𝓝 (∫ y, f y ∂μ)))
    (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t)
    (hB : {y | len (y - x) ≤ t} ⊆ (D : Set (Fin n → ℝ)))
    (hS : μ.map Subtype.val {y | len (y - x) = t} = 0) :
    Tendsto (fun j => (m j).map Subtype.val (euclidBall x t)) atTop
      (𝓝 (μ.map Subtype.val (euclidBall x t))) := by
  obtain ⟨h₀, h₁⟩ := ball_bounds_of_vague D m μ hm x t ht hB
  refine tendsto_measure_of_le_liminf_measure_of_limsup_measure_le le_rfl
    (fun y (hy : len (y - x) < t) => hy.le) (measure_mono_null ?_ hS) h₀ h₁
  intro y hy
  exact le_antisymm hy.1 (not_lt.1 hy.2)

end PLaplace

end
