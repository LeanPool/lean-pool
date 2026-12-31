/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicSupportFaceBounds
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictDirectionSequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-!
# Approaching a direction through a dense family

A dense sequence contains sequences approaching any interior direction strictly from either
side. These selections are used to extend directedness to all directions in Theorem A.4(a) of
arXiv:1908.09040v3.
-/

@[expose] public section

open Filter LPPDifferentiability LPP.Busemann
open scoped NNReal Topology

namespace LPP.GeodesicGeometry

/-- From a dense family of interior directions, we can select a sequence strictly
to the left of any given interior direction and converging to it. This is the
left-sided dense selection used in the extension step of Theorem A.4(a) of
arXiv:1908.09040v3, using the dense selection in the proof of
Theorem 4.3 of arXiv:1510.00860v1. -/
theorem exists_dense_directions_from_left
    (D : ℕ → InteriorDirection) (hDense : DenseRange D)
    (ξ : InteriorDirection) :
    ∃ i : ℕ → ℕ,
      (∀ n, (D (i n)).val.1 < ξ.val.1) ∧
      Tendsto (fun n => D (i n)) atTop (𝓝 ξ) := by
  -- Choose explicit comparison directions that approach ξ from the left.
  obtain ⟨l, _, hside, hl, _⟩ :=
    exists_strict_left_right_direction_sequences ξ
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hRadiusPos (n : ℕ) : 0 < radius n := by
    dsimp only [radius]
    positivity
  have hRadiusZero : Tendsto radius atTop (𝓝 0) := by
    simpa only [radius] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let U (n : ℕ) : Set InteriorDirection :=
    {ζ | ζ.val.1 < ξ.val.1} ∩ Metric.ball (l n) (radius n)
  have hcoord : Continuous (fun ζ : InteriorDirection => ζ.val.1) := by
    fun_prop
  have hOpen (n : ℕ) : IsOpen (U n) :=
    (isOpen_Iio.preimage hcoord).inter Metric.isOpen_ball
  -- Density selects a sequence from shrinking open neighborhoods on the left.
  have hNonempty (n : ℕ) : (U n).Nonempty := by
    refine ⟨l n, (hside n).1, ?_⟩
    simpa only [Metric.mem_ball, dist_self] using hRadiusPos n
  choose i hi using fun n => hDense.exists_mem_open (hOpen n) (hNonempty n)
  -- The shrinking radii force the selected points to converge to ξ.
  have hDist : Tendsto (fun n => dist (l n) (D (i n))) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => (dist_nonneg : 0 ≤ dist (l n) (D (i n))))
      (fun n => ?_) hRadiusZero
    rw [dist_comm]
    exact (Metric.mem_ball.mp (hi n).2).le
  refine ⟨i, fun n => (hi n).1, ?_⟩
  exact hl.congr_dist hDist

/-- From a dense family of interior directions, we can select a sequence strictly
to the right of any given interior direction and converging to it. This reuses the
right-sided dense selection in the proof of Theorem 4.3 of arXiv:1510.00860v1, used
in the extension step of Theorem A.4(a) of arXiv:1908.09040v3. -/
theorem exists_dense_directions_from_right
    (D : ℕ → InteriorDirection) (hDense : DenseRange D)
    (ξ : InteriorDirection) :
    ∃ i : ℕ → ℕ,
      (∀ n, ξ.val.1 < (D (i n)).val.1) ∧
      Tendsto (fun n => D (i n)) atTop (𝓝 ξ) := by
  exact LPP.Busemann.exists_dense_directions_from_right D hDense ξ

/-- From a dense family of interior directions, we can select sequences approaching
any interior direction from the left and right. This combines the
two dense selections used in the extension step of Theorem A.4(a) of
arXiv:1908.09040v3. -/
theorem exists_dense_directions_from_both_sides
    (D : ℕ → InteriorDirection) (hDense : DenseRange D)
    (ξ : InteriorDirection) :
    ∃ iLeft iRight : ℕ → ℕ,
      (∀ n, (D (iLeft n)).val.1 < ξ.val.1) ∧
      (∀ n, ξ.val.1 < (D (iRight n)).val.1) ∧
      Tendsto (fun n => D (iLeft n)) atTop (𝓝 ξ) ∧
      Tendsto (fun n => D (iRight n)) atTop (𝓝 ξ) := by
  -- Choose a sequence on each side using the one-sided results.
  obtain ⟨iLeft, hLeftSide, hLeftTendsto⟩ :=
    exists_dense_directions_from_left D hDense ξ
  obtain ⟨iRight, hRightSide, hRightTendsto⟩ :=
    exists_dense_directions_from_right D hDense ξ
  exact ⟨iLeft, iRight, hLeftSide, hRightSide, hLeftTendsto, hRightTendsto⟩

end LPP.GeodesicGeometry
