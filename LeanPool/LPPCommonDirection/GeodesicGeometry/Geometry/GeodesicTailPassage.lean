/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsSemiInfiniteGeodesic
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.GeodesicSegments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
public import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicCocycleConfinement
import Mathlib.Tactic

/-!
# Geodesic tails and their directions

Tails of a semi-infinite geodesic remain geodesics and have the same normalized direction
cluster points. Passage values along their finite segments are the corresponding sums of used
weights, as needed in Theorem A.4 of arXiv:1908.09040v3.
-/

@[expose] public section

open LPPDifferentiability
open Filter
open scoped Topology

namespace LPP.GeodesicGeometry

private noncomputable def horizontalDisplacementRatio
    (x : Lattice) (π : ℕ → Lattice) (n : ℕ) : ℝ :=
  (((π n).1 - x.1 : ℤ) : ℝ) / (n : ℝ)

private noncomputable def tailHorizontalDisplacementRatio
    (π : ℕ → Lattice) (m n : ℕ) : ℝ :=
  (((π (n + m)).1 - (π m).1 : ℤ) : ℝ) / (n : ℝ)

private noncomputable def normalizedRayPoint (π : ℕ → Lattice) (n : ℕ) : ℝ × ℝ :=
  (((π n).1 : ℝ) / (n : ℝ), ((π n).2 : ℝ) / (n : ℝ))

/-- A normalized cluster point of an up-right ray gives the same horizontal
displacement-ratio cluster point. This is a deterministic normalization helper for
Theorem A.4(a) of arXiv:1908.09040v3, used to compare a ray with its tail. -/
private theorem horizontalRatio_cluster_of_normalizedRay
    (x : Lattice) (π : ℕ → Lattice) (η : ℝ × ℝ)
    (hη : MapClusterPt η atTop (normalizedRayPoint π)) :
    MapClusterPt η.1 atTop (horizontalDisplacementRatio x π) := by
  -- Extract a convergent subsequence and remove the fixed root contribution.
  obtain ⟨φ, hConverges, hφTop⟩ := MapClusterPt.exists_seq_tendsto hη
  have hFirst : Tendsto (fun k : ℕ => ((π (φ k)).1 : ℝ) / (φ k : ℝ))
      atTop (𝓝 η.1) := by
    simpa only [Function.comp_def, normalizedRayPoint] using hConverges.fst_nhds
  have hRoot : Tendsto (fun k : ℕ => (x.1 : ℝ) / (φ k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (x.1 : ℝ)).comp hφTop
  have hRatio : Tendsto
      (fun k : ℕ => horizontalDisplacementRatio x π (φ k)) atTop (𝓝 η.1) := by
    have h := hFirst.sub hRoot
    have hEq (k : ℕ) :
        horizontalDisplacementRatio x π (φ k) =
          ((π (φ k)).1 : ℝ) / (φ k : ℝ) - (x.1 : ℝ) / (φ k : ℝ) := by
      simp [horizontalDisplacementRatio, Int.cast_sub, sub_div]
    simpa only [Function.comp_def, hEq, sub_zero] using h
  exact MapClusterPt.of_comp hφTop hRatio.mapClusterPt

private theorem tailHorizontalRatio_cluster_iff
    (x : Lattice) (π : ℕ → Lattice) (m : ℕ) (z : ℝ) :
    MapClusterPt z atTop (tailHorizontalDisplacementRatio π m) ↔
      MapClusterPt z atTop (horizontalDisplacementRatio x π) := by
  let c : ℝ := (((π m).1 - x.1 : ℤ) : ℝ)
  -- The ratios at the two roots differ by factors tending to one and a fixed
  -- root offset divided by time.
  have hFactor : Tendsto (fun n : ℕ => (n : ℝ) / ((n + m : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (m : ℝ)
    simpa using h
  have hFactorInv : Tendsto
      (fun n : ℕ => ((n + m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hInv := hFactor.inv₀ one_ne_zero
    have hEq : ∀ᶠ n : ℕ in atTop,
        ((n + m : ℕ) : ℝ) / (n : ℝ) =
          ((n : ℝ) / ((n + m : ℕ) : ℝ))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hdenReal : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hnReal, hdenReal]
    simpa using hInv.congr' (hEq.mono fun _ h => h.symm)
  have hCOverN : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have hCOverShift : Tendsto (fun n : ℕ => c / ((n + m : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hEq : ∀ᶠ n : ℕ in atTop,
        c / ((n + m : ℕ) : ℝ) =
          (c / (n : ℝ)) * ((n : ℝ) / ((n + m : ℕ) : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hdenReal : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hnReal, hdenReal]
    simpa using (hCOverN.mul hFactor).congr' (hEq.mono fun _ h => h.symm)
  have hForwardFormula (n : ℕ) (hn : 0 < n) :
      horizontalDisplacementRatio x π (n + m) =
        tailHorizontalDisplacementRatio π m n *
          ((n : ℝ) / ((n + m : ℕ) : ℝ)) +
        c / ((n + m : ℕ) : ℝ) := by
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hdenReal : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [horizontalDisplacementRatio, tailHorizontalDisplacementRatio, c]
    push_cast
    field_simp [hnReal, hdenReal]
    ring
  have hBackwardFormula (n : ℕ) (hn : 0 < n) :
      tailHorizontalDisplacementRatio π m n =
        horizontalDisplacementRatio x π (n + m) *
          (((n + m : ℕ) : ℝ) / (n : ℝ)) - c / (n : ℝ) := by
    have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hdenReal : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [horizontalDisplacementRatio, tailHorizontalDisplacementRatio, c]
    push_cast
    field_simp [hnReal, hdenReal]
    ring
  constructor
  · intro hTail
    -- Transfer a tail-ratio subsequence to the shifted original ray.
    obtain ⟨φ, hConverges, hφTop⟩ := MapClusterPt.exists_seq_tendsto hTail
    have hRatio : Tendsto (fun k : ℕ => tailHorizontalDisplacementRatio π m (φ k))
        atTop (𝓝 z) := by
      simpa only [Function.comp_def] using hConverges
    have hShifted : Tendsto (fun k : ℕ => horizontalDisplacementRatio x π (φ k + m))
        atTop (𝓝 z) := by
      have h := (hRatio.mul (hFactor.comp hφTop)).add (hCOverShift.comp hφTop)
      have hEq : ∀ᶠ k : ℕ in atTop,
          horizontalDisplacementRatio x π (φ k + m) =
            tailHorizontalDisplacementRatio π m (φ k) *
              ((φ k : ℝ) / ((φ k + m : ℕ) : ℝ)) +
            c / ((φ k + m : ℕ) : ℝ) := by
        filter_upwards [hφTop.eventually (eventually_gt_atTop (0 : ℕ))]
          with k hk
        simpa only [Nat.add_comm] using hForwardFormula (φ k) hk
      simpa using h.congr' (hEq.mono fun _ h => h.symm)
    have hShiftedCluster : MapClusterPt z atTop
        (fun n : ℕ => horizontalDisplacementRatio x π (n + m)) :=
      MapClusterPt.of_comp hφTop hShifted.mapClusterPt
    have hShift : MapClusterPt z atTop
        (fun n : ℕ => horizontalDisplacementRatio x π (n + m)) ↔
          MapClusterPt z atTop (horizontalDisplacementRatio x π) := by
      change MapClusterPt z atTop
          (horizontalDisplacementRatio x π ∘ fun n => n + m) ↔
        MapClusterPt z atTop (horizontalDisplacementRatio x π)
      rw [mapClusterPt_comp, map_add_atTop_eq_nat]
    exact hShift.mp hShiftedCluster
  · intro hOriginal
    -- Transfer a shifted original-ratio subsequence back to the tail.
    have hShift : MapClusterPt z atTop
        (fun n : ℕ => horizontalDisplacementRatio x π (n + m)) := by
      change MapClusterPt z atTop
        (horizontalDisplacementRatio x π ∘ fun n => n + m)
      rw [mapClusterPt_comp, map_add_atTop_eq_nat]
      exact hOriginal
    obtain ⟨φ, hConverges, hφTop⟩ := MapClusterPt.exists_seq_tendsto hShift
    have hRatio : Tendsto
        (fun k : ℕ => horizontalDisplacementRatio x π (φ k + m))
        atTop (𝓝 z) := by
      simpa only [Function.comp_def] using hConverges
    have hTail : Tendsto (fun k : ℕ => tailHorizontalDisplacementRatio π m (φ k))
        atTop (𝓝 z) := by
      have h := (hRatio.mul (hFactorInv.comp hφTop)).sub (hCOverN.comp hφTop)
      have hEq : ∀ᶠ k : ℕ in atTop,
          tailHorizontalDisplacementRatio π m (φ k) =
            horizontalDisplacementRatio x π (φ k + m) *
              (((φ k + m : ℕ) : ℝ) / (φ k : ℝ)) - c / (φ k : ℝ) := by
        filter_upwards [hφTop.eventually (eventually_gt_atTop (0 : ℕ))]
          with k hk
        simpa only [Nat.add_comm] using hBackwardFormula (φ k) hk
      simpa using h.congr' (hEq.mono fun _ h => h.symm)
    exact MapClusterPt.of_comp hφTop hTail.mapClusterPt

private theorem normalizedRay_tail_cluster_iff
    (x : Lattice) (π : ℕ → Lattice) (hStart : π 0 = x)
    (hRay : IsUpRightRay π) (m : ℕ) (η : ℝ × ℝ) :
    MapClusterPt η atTop (normalizedRayPoint (fun n => π (m + n))) ↔
      MapClusterPt η atTop (normalizedRayPoint π) := by
  let tail : ℕ → Lattice := fun n => π (m + n)
  have hTailStart : tail 0 = π m := by simp [tail]
  have hTailRay : IsUpRightRay tail := by
    intro n
    simpa only [tail, Nat.add_assoc] using hRay (m + n)
  -- Transfer horizontal-ratio cluster points between the two root times.
  have hRatioEquiv := tailHorizontalRatio_cluster_iff x π m η.1
  constructor
  · intro hTailCluster
    have hTailRatio := horizontalRatio_cluster_of_normalizedRay
      (π m) tail η hTailCluster
    have hUsedRatio : MapClusterPt η.1 atTop (tailHorizontalDisplacementRatio π m) := by
      have hEq : horizontalDisplacementRatio (π m) tail =
          tailHorizontalDisplacementRatio π m := by
        funext n
        dsimp [horizontalDisplacementRatio, tailHorizontalDisplacementRatio, tail]
        rw [Nat.add_comm m n]
      rw [hEq] at hTailRatio
      exact hTailRatio
    have hOriginalRatio := hRatioEquiv.mp hUsedRatio
    have hOriginalCluster :=
      LPP.Busemann.normalized_ray_cluster_of_horizontal_ratio_cluster
        x π hStart hRay η.1 hOriginalRatio
    -- An up-right ray has unit normalized coordinate sum, fixing the second coordinate.
    have hUnit := (LPP.Busemann.ordinary_ray_normalized_cluster_bounds
      (π m) tail hTailStart hTailRay).2.2.2 η hTailCluster
    have hPoint : η = (η.1, 1 - η.1) := by
      apply Prod.ext
      · rfl
      · dsimp
        linarith
    rw [hPoint]
    exact hOriginalCluster
  · intro hOriginalCluster
    have hOriginalRatio := horizontalRatio_cluster_of_normalizedRay
      x π η hOriginalCluster
    have hUsedRatio := hRatioEquiv.mpr hOriginalRatio
    have hTailRatio : MapClusterPt η.1 atTop
        (horizontalDisplacementRatio (π m) tail) := by
      have hEq : horizontalDisplacementRatio (π m) tail =
          tailHorizontalDisplacementRatio π m := by
        funext n
        dsimp [horizontalDisplacementRatio, tailHorizontalDisplacementRatio, tail]
        rw [Nat.add_comm m n]
      rw [hEq]
      exact hUsedRatio
    have hTailCluster :=
      LPP.Busemann.normalized_ray_cluster_of_horizontal_ratio_cluster
        (π m) tail hTailStart hTailRay η.1 hTailRatio
    -- The original ray's unit sum identifies the same two-coordinate limit.
    have hUnit := (LPP.Busemann.ordinary_ray_normalized_cluster_bounds
      x π hStart hRay).2.2.2 η hOriginalCluster
    have hPoint : η = (η.1, 1 - η.1) := by
      apply Prod.ext
      · rfl
      · dsimp
        linarith
    rw [hPoint]
    exact hTailCluster

/-- Every tail of a semi-infinite geodesic is a semi-infinite geodesic rooted
at its first vertex. This follows from the finite-segment definition in Section 2.4
of arXiv:1510.00860v1 and supports Theorem A.4 of arXiv:1908.09040v3. -/
theorem isSemiInfiniteGeodesic_tail
    (ω : Environment) (x : Lattice) (π : ℕ → Lattice)
    (hπ : IsSemiInfiniteGeodesic ω x π) (m : ℕ) :
    IsSemiInfiniteGeodesic ω (π m) (fun n => π (m + n)) := by
  -- The tail starts at the selected vertex and inherits every unit step.
  refine ⟨by simp, ?_, ?_⟩
  · intro n
    simpa only [Nat.add_assoc] using hπ.2.1 (m + n)
  -- A segment of the tail is the same maximizing segment in the original ray.
  intro k N hN
  obtain ⟨d, p, hLength, hTrace, hMax⟩ := hπ.2.2 (m + k) N hN
  refine ⟨d, p, hLength, ?_, hMax⟩
  intro i
  simpa only [Nat.add_assoc] using hTrace i

/-- The passage value along a finite segment of a geodesic tail is exactly the
sum of the weights on its used vertices, with the terminal vertex excluded.
This uses the finite-geodesic definition in Section 2.4 of arXiv:1510.00860v1
and the passage convention (2.1) of arXiv:1908.09040v3. -/
theorem lastPassage_eq_usedEdgeSum_of_isSemiInfiniteGeodesic
    (ω : Environment) (x : Lattice) (π : ℕ → Lattice)
    (hπ : IsSemiInfiniteGeodesic ω x π) (m N : ℕ) (hN : 0 < N) :
    lastPassage ω (π m) (natDisplacement (π m) (π (m + N))) =
      ∑ i : Fin N, ω (π (m + i.val)) := by
  -- Use the maximizing finite path given for this segment of the ray.
  obtain ⟨d, p, hLength, hTrace, hMax⟩ := hπ.2.2 m N hN
  have hEndTrace : p.vertex (Fin.last (d.1 + d.2)) = π (m + N) := by
    simpa only [Fin.val_last, hLength] using
      hTrace (Fin.last (d.1 + d.2))
  have hEndpoint : π m + ((d.1 : ℤ), (d.2 : ℤ)) = π (m + N) := by
    calc
      _ = p.vertex (Fin.last (d.1 + d.2)) := p.finish.symm
      _ = π (m + N) := hEndTrace
  have hDisplacement : d = natDisplacement (π m) (π (m + N)) :=
    natDisplacement_unique (π m) (π (m + N)) d hEndpoint
      (hπ.2.1.monotone (by omega))
  -- Rewrite the maximizing path weight by its exact trace on the ray.
  have hWeight : pathWeight ω p =
      ∑ i : Fin N, ω (π (m + i.val)) := by
    unfold pathWeight
    rw [← hLength]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hTrace i.castSucc, Fin.val_castSucc]
  calc
    lastPassage ω (π m) (natDisplacement (π m) (π (m + N))) =
        lastPassage ω (π m) d := by rw [hDisplacement]
    _ = pathWeight ω p := hMax.symm
    _ = ∑ i : Fin N, ω (π (m + i.val)) := hWeight

/-- A semi-infinite geodesic and each of its tails have exactly the same
normalized direction cluster points. This deterministic finite-root normalization
supports the directedness statement of Theorem A.4(a) of arXiv:1908.09040v3. -/
theorem isDirectedInto_tail_iff
    (ω : Environment) (x : Lattice) (π : ℕ → Lattice)
    (hπ : IsSemiInfiniteGeodesic ω x π) (m : ℕ) (A : Set Quadrant) :
    IsDirectedInto (fun n => π (m + n)) A ↔ IsDirectedInto π A := by
  have hCluster := normalizedRay_tail_cluster_iff x π hπ.1 hπ.2.1 m
  constructor
  · intro hTail η hη
    exact hTail η ((hCluster η).mpr hη)
  · intro hOriginal η hη
    exact hOriginal η ((hCluster η).mp hη)

end LPP.GeodesicGeometry
