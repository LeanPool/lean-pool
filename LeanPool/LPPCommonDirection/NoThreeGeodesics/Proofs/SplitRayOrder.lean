/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.HeightOrder
public import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicClusterBounds
public import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicPrefixOrder
import Mathlib.Tactic

/-!
# Order of rays after an initial split

Finite-path uniqueness prevents geodesics with opposite first steps from meeting later. Their
horizontal order persists, and strictly separated faces eventually give strict coordinate order.
This supports Remark 4.4(2) of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open Filter MeasureTheory
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem locallyRightmost_of_unique
    (ω : WeightEnvironment)
    (hUnique : ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p))
    (y : Lattice) (π : ℕ → Lattice)
    (hπ : GeodesicGeometry.IsSemiInfiniteGeodesic ω y π) :
    IsLocallyRightmostGeodesic ω y π := by
  refine ⟨hπ.1, hπ.2.1, ?_⟩
  intro m N hN
  obtain ⟨d, p, hd, hpTrace, hpWeight⟩ := hπ.2.2 m N hN
  refine ⟨d, p, hd, hpTrace, hpWeight, ?_⟩
  intro q hq i
  have hqp : q = p := hUnique (π m) d (hq.trans hpWeight.symm)
  subst q
  exact ⟨le_rfl, le_rfl⟩

/-- Opposite first steps cannot meet later under finite-path uniqueness (Remark 4.4(2)). -/
theorem finite_geodesics_no_remeeting
    (ω : WeightEnvironment)
    (hUnique : ∀ (u : Lattice) (d : ℕ × ℕ),
      Function.Injective (fun p : Path u d => pathWeight ω p))
    (y : Lattice) (π ρ : ℕ → Lattice)
    (hπ : GeodesicGeometry.IsSemiInfiniteGeodesic ω y π)
    (hρ : GeodesicGeometry.IsSemiInfiniteGeodesic ω y ρ)
    (hπFirst : π 1 = y + e₁) (hρFirst : ρ 1 = y + e₂) :
    ∀ n : ℕ, 0 < n → π n ≠ ρ n := by
  intro n hn hMeet
  -- Unique maximizing segments make both rays locally rightmost.
  have hFirstEq := locallyRightmostGeodesic_eq_prefix_of_meet ω y π ρ
    (locallyRightmost_of_unique ω hUnique y π hπ)
    (locallyRightmost_of_unique ω hUnique y ρ hρ) n hMeet 1 hn
  rw [hπFirst, hρFirst] at hFirstEq
  have hNe : y + latticeEast ≠ y + latticeNorth := by
    intro h
    have := congrArg Prod.fst h
    change y.1 + 1 = y.1 + 0 at this
    omega
  exact hNe hFirstEq

/-- Opposite, nonmeeting up-right rays retain their horizontal order (Remark 4.4(2)). -/
theorem nonmeeting_opposite_paths_order
    (y : Lattice) (π ρ : ℕ → Lattice)
    (hπ : IsUpRightRay π) (hρ : IsUpRightRay ρ)
    (hπStart : π 0 = y) (hρStart : ρ 0 = y)
    (hπFirst : π 1 = y + e₁) (hρFirst : ρ 1 = y + e₂)
    (hNoMeet : ∀ n : ℕ, 0 < n → π n ≠ ρ n) :
    ∀ n : ℕ, 0 < n → (ρ n).1 < (π n).1 := by
  intro n hn
  -- Shift the rays to their opposite first steps and preserve their strict height order.
  let p : ℕ → Lattice := fun k => π (k + 1)
  let q : ℕ → Lattice := fun k => ρ (k + 1)
  have hpStep : ∀ k, p (k + 1) = p k + (1, 0) ∨ p (k + 1) = p k + (0, 1) := by
    intro k
    simpa only [p] using hπ (k + 1)
  have hqStep : ∀ k, q (k + 1) = q k + (1, 0) ∨ q (k + 1) = q k + (0, 1) := by
    intro k
    simpa only [q] using hρ (k + 1)
  have hInitialLevel : (p 0).1 + (p 0).2 = (q 0).1 + (q 0).2 := by
    change (π 1).1 + (π 1).2 = (ρ 1).1 + (ρ 1).2
    rw [hπFirst, hρFirst]
    change (y.1 + 1) + (y.2 + 0) = (y.1 + 0) + (y.2 + 1)
    omega
  have hInitialHeight : (p 0).2 < (q 0).2 := by
    change (π 1).2 < (ρ 1).2
    rw [hπFirst, hρFirst]
    change y.2 + 0 < y.2 + 1
    omega
  have hAvoidShifted : ∀ k, k ≤ n - 1 → p k ≠ q k := by
    intro k hk
    simpa only [p, q] using hNoMeet (k + 1) (by omega)
  have hFinalHeight : (p (n - 1)).2 < (q (n - 1)).2 :=
    (LPPDifferentiability.up_right_paths_strict_height_order_iff_of_disjoint
      p q (n - 1) hpStep hqStep hInitialLevel hAvoidShifted).mp hInitialHeight
  have hIndex : n - 1 + 1 = n := by omega
  have hFinalHeightAtN : (π n).2 < (ρ n).2 := by
    simpa only [p, q, hIndex] using hFinalHeight
  have hπLevel : (π n).1 + (π n).2 = y.1 + y.2 + (n : ℤ) := by
    rw [← hπStart]
    exact hπ.level n
  have hρLevel : (ρ n).1 + (ρ n).2 = y.1 + y.2 + (n : ℤ) := by
    rw [← hρStart]
    exact hρ.level n
  omega

/-- Strictly ordered gradient faces force the corresponding normalized rays into strict
coordinate order eventually (Remark 4.4(2)). -/
theorem eventually_west_of_strict_face_order
    (g : DifferentiableShape)
    (left right : Direction → Direction)
    (hInterval : ∀ ξ η : Direction,
      η ∈ 𝒰[g, ξ] ↔
        (left ξ).val.1 ≤ η.val.1 ∧ η.val.1 ≤ (right ξ).val.1)
    (ω : WeightEnvironment) (y : Lattice)
    (ξ ζ : Direction) (π ρ : ℕ → Lattice)
    (hπGeo : GeodesicGeometry.IsSemiInfiniteGeodesic ω y π)
    (hπDir : IsFaceDirected g ξ π)
    (hρGeo : GeodesicGeometry.IsSemiInfiniteGeodesic ω y ρ)
    (hρDir : IsFaceDirected g ζ ρ)
    (hGap : (right ξ).val.1 < (left ζ).val.1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (π n).1 < (ρ n).1 := by
  -- The face bounds control the limsup and liminf of the normalized coordinates.
  let a : ℕ → ℝ := fun n => (((π n).1 - y.1 : ℤ) : ℝ) / (n : ℝ)
  let b : ℕ → ℝ := fun n => (((ρ n).1 - y.1 : ℤ) : ℝ) / (n : ℝ)
  have hπBounds := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    y π hπGeo.1 hπGeo.2.1 (𝒰[g, ξ]) (left ξ) (right ξ)
    (fun η hη => by
      have h := (hInterval ξ η).mp hη
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) hπDir
  have hρBounds := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    y ρ hρGeo.1 hρGeo.2.1 (𝒰[g, ζ]) (left ζ) (right ζ)
    (fun η hη => by
      have h := (hInterval ζ η).mp hη
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩) hρDir
  have hπData := LPP.Busemann.ordinary_ray_normalized_cluster_bounds
    y π hπGeo.1 hπGeo.2.1
  have hρData := LPP.Busemann.ordinary_ray_normalized_cluster_bounds
    y ρ hρGeo.1 hρGeo.2.1
  have haBounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) a :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hπData.1 n).2)
  have hbBounded : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) b :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hρData.1 n).1)
  -- A midpoint in the face gap eventually separates the two ratios.
  let m : ℝ := (((right ξ).val.1 : ℝ) + ((left ζ).val.1 : ℝ)) / 2
  have hGapReal : ((right ξ).val.1 : ℝ) < ((left ζ).val.1 : ℝ) := by exact_mod_cast hGap
  have hRightLt : ((right ξ).val.1 : ℝ) < m := by dsimp [m]; linarith
  have hLtLeft : m < ((left ζ).val.1 : ℝ) := by dsimp [m]; linarith
  have hA : ∀ᶠ n in atTop, a n < m :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hπBounds.2 hRightLt) haBounded
  have hB : ∀ᶠ n in atTop, m < b n :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hLtLeft hρBounds.1) hbBounded
  have hPos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
    exact_mod_cast hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hA.and hB).and hPos)
  -- Clear the positive denominator and return to lattice coordinates.
  refine ⟨N, ?_⟩
  intro n hn
  have hRat : a n < b n := (hN n hn).1.1.trans (hN n hn).1.2
  have hDiffReal :
      (((π n).1 - y.1 : ℤ) : ℝ) < (((ρ n).1 - y.1 : ℤ) : ℝ) := by
    dsimp [a, b] at hRat
    exact (div_lt_div_iff_of_pos_right (hN n hn).2).mp hRat
  have hDiff : (π n).1 - y.1 < (ρ n).1 - y.1 := by exact_mod_cast hDiffReal
  omega


end LPP.NoThreeGeodesics
