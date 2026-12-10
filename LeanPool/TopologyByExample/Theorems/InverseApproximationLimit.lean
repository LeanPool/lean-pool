/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.InverseApproximationMaps
public import LeanPool.TopologyByExample.Theorems.IndecomposableInverseLimits

/-!
# Homeomorphisms from approximately commuting interval maps

Geometrically controlled changes of all earlier coordinates give uniform
limits of continuous maps. Their limits satisfy the bonding equations.
Surjectivity of the original interval maps makes the resulting limit map
onto, and quantitative point separation makes it injective.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Filter unitInterval

namespace TopologyByExample.InverseApproximation

/-- Quantitative data for an approximately commuting sequence of interval maps. -/
structure ApproximateSystem (X : Type*) [TopologicalSpace X] where
  /-- The interval bonding maps. -/
  bonding : ℕ → C(I, I)
  /-- Surjective coordinate approximations. -/
  coordinate : ℕ → C(X, I)
  /-- A positive separation scale for each coordinate. -/
  radius : ℕ → ℝ
  /-- Every separation scale is positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Every original coordinate map is onto. -/
  onto : ∀ i, Function.Surjective (coordinate i)
  /-- Each new coordinate changes earlier approximations by a summable amount. -/
  step_bound : ∀ i n, i ≤ n → ∀ x,
    dist (coordinateApproximation bonding coordinate i n x)
      (coordinateApproximation bonding coordinate i (n + 1) x) ≤ radius i / 2 / 2 ^ n
  /-- Some coordinate separates each distinct pair by more than twice its error bound. -/
  separates : ∀ x y, x ≠ y → ∃ i, 2 * radius i < dist (coordinate i x) (coordinate i y)

namespace ApproximateSystem

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (D : ApproximateSystem X)

/-- The coordinate sequences satisfy their geometric increment bounds uniformly. -/
theorem dist_step_le (i n : ℕ) :
    dist (coordinateApproximation D.bonding D.coordinate i n)
      (coordinateApproximation D.bonding D.coordinate i (n + 1)) ≤ D.radius i / 2 / 2 ^ n := by
  have hr := D.radius_pos i
  by_cases hin : i ≤ n
  · exact (ContinuousMap.dist_le (by positivity)).mpr (D.step_bound i n hin)
  · rw [coordinateApproximation_eq_initial _ _ i n (by omega),
      coordinateApproximation_eq_initial _ _ i (n + 1) (by omega), dist_self]
    positivity

/-- Each coordinate row is a Cauchy sequence in the uniform metric. -/
theorem cauchy_coordinate (i : ℕ) :
    CauchySeq (coordinateApproximation D.bonding D.coordinate i) :=
  cauchySeq_of_le_geometric_two (C := D.radius i) (D.dist_step_le i)

/-- The continuous uniform limit of one coordinate row. -/
def limitCoordinate (i : ℕ) : C(X, I) :=
  (cauchySeq_tendsto_of_complete (D.cauchy_coordinate i)).choose

/-- Coordinate approximations converge uniformly to their chosen continuous limits. -/
theorem tendsto_limitCoordinate (i : ℕ) :
    Tendsto (coordinateApproximation D.bonding D.coordinate i) atTop (𝓝 (D.limitCoordinate i)) :=
  (cauchySeq_tendsto_of_complete (D.cauchy_coordinate i)).choose_spec

/-- The geometric tail controls the uniform approximation error. -/
theorem dist_limitCoordinate_le (i n : ℕ) :
    dist (coordinateApproximation D.bonding D.coordinate i n) (D.limitCoordinate i) ≤
      D.radius i / 2 ^ n :=
  dist_le_of_le_geometric_two_of_tendsto (C := D.radius i) (D.dist_step_le i)
    (D.tendsto_limitCoordinate i) n

/-- Original coordinate maps are uniformly within their specified separation error. -/
theorem dist_coordinate_limit_le (i : ℕ) (x : X) :
    dist (D.coordinate i x) (D.limitCoordinate i x) ≤ D.radius i := by
  have h := (ContinuousMap.dist_apply_le_dist x).trans (D.dist_limitCoordinate_le i 0)
  simpa only [coordinateApproximation_eq_initial _ _ i 0 (Nat.zero_le i), pow_zero,
    div_one] using h

/-- Uniform coordinate limits satisfy the actual bonding equations. -/
theorem bonding_limitCoordinate (i : ℕ) (x : X) :
    D.bonding i (D.limitCoordinate (i + 1) x) = D.limitCoordinate i x := by
  have hleft := (D.bonding i).continuous.continuousAt.tendsto.comp
    ((continuous_eval_const x).tendsto _ |>.comp (D.tendsto_limitCoordinate (i + 1)))
  have hright := (continuous_eval_const x).tendsto _ |>.comp (D.tendsto_limitCoordinate i)
  have he : (fun n ↦ D.bonding i (coordinateApproximation D.bonding D.coordinate (i + 1) n x))
      =ᶠ[atTop] (fun n ↦ coordinateApproximation D.bonding D.coordinate i n x) := by
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    exact congrArg (fun h : C(X, I) ↦ h x)
      (bonding_coordinateApproximation D.bonding D.coordinate i n hn)
  exact tendsto_nhds_unique (hleft.congr' he) hright

/-- The limiting continuous map into the actual inverse limit. -/
def limitMap : C(X, SequentialInverseLimit.Limit (X := fun _ ↦ I) D.bonding) :=
  SequentialInverseLimit.lift D.bonding D.limitCoordinate D.bonding_limitCoordinate

/-- The coordinate separation bounds make the limiting map injective. -/
theorem injective_limitMap : Function.Injective D.limitMap := by
  intro x y he
  by_contra hxy
  obtain ⟨i, hi⟩ := D.separates x y hxy
  have he' : D.limitCoordinate i x = D.limitCoordinate i y :=
    congrArg (fun z : SequentialInverseLimit.Limit (X := fun _ ↦ I) D.bonding ↦ z.val i) he
  have hbound := dist_triangle (D.coordinate i x) (D.limitCoordinate i x) (D.coordinate i y)
  rw [he', dist_comm (D.limitCoordinate i y)] at hbound
  have hxerr := D.dist_coordinate_limit_le i x
  rw [he'] at hxerr
  linarith [D.dist_coordinate_limit_le i y]

/-- Surjectivity of every approximate coordinate makes the actual limit map onto. -/
theorem surjective_limitMap : Function.Surjective D.limitMap := by
  intro y
  apply (SequentialInverseLimit.mem_compact_iff_projections (X := fun _ ↦ I) D.bonding
    (isCompact_range D.limitMap.continuous) y).mpr
  intro i
  have hclosed : IsClosed (range (D.limitCoordinate i)) :=
    (isCompact_range (D.limitCoordinate i).continuous).isClosed
  have hy : y.val i ∈ range (D.limitCoordinate i) := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ D.radius i / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (D.radius i)
    obtain ⟨n, hn, hsmall⟩ := (eventually_ge_atTop i |>.and (ht.eventually (gt_mem_nhds hε))).exists
    obtain ⟨x, hx⟩ := D.onto n (y.val n)
    have hval : coordinateApproximation D.bonding D.coordinate i n x = y.val i := by
      rw [coordinateApproximation_eq_transition _ _ i n hn]
      change transition D.bonding i n (D.coordinate n x) = y.val i
      rw [hx]
      exact transition_projection D.bonding i n hn y
    refine ⟨D.limitCoordinate i x, mem_range_self x, ?_⟩
    have he := (ContinuousMap.dist_apply_le_dist x).trans (D.dist_limitCoordinate_le i n)
    rw [hval] at he
    exact he.trans_lt hsmall
  obtain ⟨x, hx⟩ := hy
  exact ⟨D.limitMap x, mem_range_self x, hx⟩

/-- Quantitatively controlled approximate interval systems produce an actual homeomorphism. -/
def homeomorph : X ≃ₜ SequentialInverseLimit.Limit (X := fun _ ↦ I) D.bonding :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective D.limitMap
    ⟨D.injective_limitMap, D.surjective_limitMap⟩) D.limitMap.continuous

end ApproximateSystem
end TopologyByExample.InverseApproximation
