/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import Mathlib.Tactic

/-!
# Direction limits and nontrivial rays

The first coordinate determines convergence of unit directions, and a nontrivial geodesic uses
both step types. Constancy inside a gradient face extends endpoint limits to each direction in
that face, as used in Theorem 3.5 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

/--
In Theorem 3.5(d), convergence of the first coordinate determines convergence to the unit
direction, including either axis.
-/
theorem process_axis_filter_le (q : Quadrant) (hq : q.1 + q.2 = 1) :
    comap (fun ξ : Direction => (ξ.val.1 : ℝ)) (𝓝 (q.1 : ℝ)) ≤
      approachDirection q := by
  -- The second coordinate is one minus the first on the unit segment.
  apply map_le_iff_le_comap.mp
  have hFirst : Tendsto (fun ξ : Direction => (ξ.val.1 : ℝ))
      (comap (fun ξ : Direction => (ξ.val.1 : ℝ)) (𝓝 (q.1 : ℝ)))
      (𝓝 (q.1 : ℝ)) := tendsto_comap
  have hSecond : Tendsto (fun ξ : Direction => (ξ.val.2 : ℝ))
      (comap (fun ξ : Direction => (ξ.val.1 : ℝ)) (𝓝 (q.1 : ℝ)))
      (𝓝 (q.2 : ℝ)) := by
    have hFun : (fun ξ : Direction => (ξ.val.2 : ℝ)) =
        (fun ξ : Direction => 1 - (ξ.val.1 : ℝ)) := by
      funext ξ
      have hs : (ξ.val.1 : ℝ) + (ξ.val.2 : ℝ) = 1 := by exact_mod_cast ξ.property.2.2
      linarith only [hs]
    have hTarget : (q.2 : ℝ) = 1 - (q.1 : ℝ) := by
      have hs : (q.1 : ℝ) + (q.2 : ℝ) = 1 := by exact_mod_cast hq
      linarith only [hs]
    rw [hFun, hTarget]
    exact tendsto_const_nhds.sub hFirst
  exact (NNReal.tendsto_coe.mp hFirst).prodMk_nhds (NNReal.tendsto_coe.mp hSecond)

/-- Section 2.1: an ordinary ray that is not an axis half-line uses both step types. -/
theorem nontrivial_ray_of_not_trivial {ω : WeightEnvironment} {u : Lattice}
    {π : ℕ → Lattice} (hπ : π ∈ 𝒢[ω,u])
    (h : ¬ IsTrivialRay u π) : IsNontrivialRay π := by
  -- If one step type never occurs, successor induction gives the other axis ray.
  have hSteps := hπ.2.1
  constructor
  · by_contra hEast
    push Not at hEast
    apply h
    right
    intro n
    induction n with
    | zero =>
        change π 0 = u + (0 : Lattice)
        exact hπ.1.trans (add_zero u).symm
    | succ n ih =>
        have hStep := (hSteps n).resolve_left (hEast n)
        rw [hStep, ih]
        ext <;> simp [add_assoc]
  · by_contra hNorth
    push Not at hNorth
    apply h
    left
    intro n
    induction n with
    | zero =>
        change π 0 = u + (0 : Lattice)
        exact hπ.1.trans (add_zero u).symm
    | succ n ih =>
        have hStep := (hSteps n).resolve_right (hNorth n)
        rw [hStep, ih]
        ext <;> simp [add_assoc]

/--
Theorem 3.5(c): a limit at the left face endpoint and constancy inside the face give the left
limit at each point of the face.
-/
theorem tendsto_left_of_face_endpoint (f : Direction → ℝ) (l ξ : Direction)
    (c : ℝ) (hBound : l.val.1 ≤ ξ.val.1)
    (hConstant : ∀ ζ : Direction, l.val.1 < ζ.val.1 → ζ.val.1 < ξ.val.1 → f ζ = c)
    (hLimit : Tendsto f (𝓝[{ζ : Direction | ζ.val.1 < l.val.1}] l) (𝓝 c)) :
    Tendsto f (𝓝[{ζ : Direction | ζ.val.1 < ξ.val.1}] ξ) (𝓝 c) := by
  -- At the endpoint use the given limit; otherwise the function is locally constant.
  rcases hBound.eq_or_lt with hEq | hLt
  · have hDirection : l = ξ := interiorDirection_eq_of_first_coordinate (by exact_mod_cast hEq)
    simpa only [hDirection] using hLimit
  · have hNear : ∀ᶠ ζ : Direction in 𝓝 ξ, l.val.1 < ζ.val.1 :=
      (continuous_fst.comp continuous_subtypeVal).continuousAt.eventually
        (Ioi_mem_nhds hLt)
    apply tendsto_const_nhds.congr'
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ζ hLower hUpper
    exact (hConstant ζ hLower hUpper).symm

/--
Theorem 3.5(c): the right endpoint formulation likewise gives the right limit at every direction
in its face.
-/
theorem tendsto_right_of_face_endpoint (f : Direction → ℝ) (ξ r : Direction)
    (c : ℝ) (hBound : ξ.val.1 ≤ r.val.1)
    (hConstant : ∀ ζ : Direction, ξ.val.1 < ζ.val.1 → ζ.val.1 < r.val.1 → f ζ = c)
    (hLimit : Tendsto f (𝓝[{ζ : Direction | r.val.1 < ζ.val.1}] r) (𝓝 c)) :
    Tendsto f (𝓝[{ζ : Direction | ξ.val.1 < ζ.val.1}] ξ) (𝓝 c) := by
  -- The interior case is constant on a one-sided neighborhood.
  rcases hBound.eq_or_lt with hEq | hLt
  · have hDirection : ξ = r := interiorDirection_eq_of_first_coordinate (by exact_mod_cast hEq)
    simpa only [hDirection] using hLimit
  · have hNear : ∀ᶠ ζ : Direction in 𝓝 ξ, ζ.val.1 < r.val.1 :=
      (continuous_fst.comp continuous_subtypeVal).continuousAt.eventually
        (Iio_mem_nhds hLt)
    apply tendsto_const_nhds.congr'
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with ζ hUpper hLower
    exact (hConstant ζ hLower hUpper).symm

end LPP.NoThreeGeodesics
