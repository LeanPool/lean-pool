/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.BallDifferentiation.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Sets.Opens
public import Mathlib.MeasureTheory.Measure.Support
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Good radii for relative closed balls

For an open `Q ⊆ ℝⁿ` and locally finite measures `m, ν` on `↥Q`, `ae_small_closedBall` shows
that for `m`-a.e. `x` every closed Euclidean ball `{y | len (y - x) ≤ r}` of small radius `r > 0`
lies in `Q`, and its relative copy `closedBallIn Q x r` has positive finite `m`-mass and finite
`ν`-mass. Small balls lie in a sup-norm ball inside `Q`, so they are compact; positivity holds on
the support of `m`, which is `m`-conull because `m` is regular on the σ-compact metric `↥Q`.
-/

public section

open MeasureTheory Filter Topology Set

namespace PLaplace.Radon

section L2Helpers

end L2Helpers

/-- In an open `Q`, for `m`-a.e. `x` every sufficiently small closed Euclidean ball centred at `x`
lies in `Q` and has positive finite `m`-mass and finite `ν`-mass. -/
theorem ae_small_closedBall {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (m ν : Measure Q)
    [IsLocallyFiniteMeasure m] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ (x : Q) ∂m, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
      {y | len (y - (x : Fin n → ℝ)) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) ∧
        0 < m (closedBallIn Q x r) ∧ m (closedBallIn Q x r) < ⊤ ∧
        ν (closedBallIn Q x r) < ⊤ := by
  have : LocallyCompactSpace Q := Q.isOpen.locallyCompactSpace
  filter_upwards [m.support_mem_ae_of_regular] with x hx
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 Q.isOpen (x : Fin n → ℝ) x.property
  refine ⟨ε, hε, fun r hr => ?_⟩
  have hf : Continuous fun y : Fin n → ℝ => len (y - (x : Fin n → ℝ)) :=
    PLaplace.continuous_len.comp (continuous_id.sub continuous_const)
  have hsub : {y | len (y - (x : Fin n → ℝ)) ≤ r} ⊆ Metric.closedBall (x : Fin n → ℝ) r :=
    fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (PLaplace.norm_le_len _).trans hy
  have hQ : {y | len (y - (x : Fin n → ℝ)) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) :=
    hsub.trans ((Metric.closedBall_subset_ball hr.2).trans hεQ)
  have hcpt : IsCompact {y | len (y - (x : Fin n → ℝ)) ≤ r} :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_le hf continuous_const) hsub
  have hcptQ : IsCompact (closedBallIn Q x r) := by
    rw [Subtype.isCompact_iff]
    unfold closedBallIn
    rwa [Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, hQ hy⟩, rfl⟩]
  have hn : {y | len (y - (x : Fin n → ℝ)) ≤ r} ∈ 𝓝 (x : Fin n → ℝ) := by
    refine hf.continuousAt.preimage_mem_nhds (t := Iic r) ?_
    rw [sub_self, PLaplace.len_zero]
    exact Iic_mem_nhds hr.1
  refine ⟨hQ, ?_, hcptQ.measure_lt_top, hcptQ.measure_lt_top⟩
  exact (Measure.mem_support_iff_forall x).1 hx _
    (continuous_subtypeVal.continuousAt.preimage_mem_nhds hn)

end PLaplace.Radon

end
