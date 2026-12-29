/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicCocycleOrder
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicCocycleConfinement
import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicClusterBounds
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.RayFaceIntervalBounds
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionBusemann
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemann
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry
import Mathlib.Tactic

/-!
# Busemann bounds from exterior geodesics

Geodesics directed into strictly separated faces are eventually ordered in horizontal
coordinate. Countably many fixed-direction geodesics therefore bound the passage-limit field of
every face-directed ray. This supports Theorem 3.5(g) of *Geodesics with a common direction in
the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem face_directed_sequence_of_ray
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ξ : Direction) (u : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = u) (hRay : IsUpRightRay π)
    (hDirected : IsFaceDirectedRay g ξ π) :
    IsFaceDirectedSequence g ξ π := by
  -- Interior face bounds make the ray escape in both coordinates.
  have hEscape := faceDirectedRay_coordinates_tendsto
    μ hμ hmoment g hShape ξ u π hStart hRay hDirected
  have hLevel (n : ℕ) :
      (π n).1 + (π n).2 = u.1 + u.2 + (n : ℤ) := by
    have h := hRay.level n
    rw [hStart] at h
    exact h
  have hNormEq : ∀ᶠ n : ℕ in atTop,
      latticeNorm (π n) = (n : ℝ) + (u.1 : ℝ) + (u.2 : ℝ) := by
    filter_upwards [hEscape.1.eventually_ge_atTop 0,
      hEscape.2.eventually_ge_atTop 0] with n hFirst hSecond
    have hFirstReal : (0 : ℝ) ≤ (π n).1 := by exact_mod_cast hFirst
    have hSecondReal : (0 : ℝ) ≤ (π n).2 := by exact_mod_cast hSecond
    have hLevelReal : ((π n).1 : ℝ) + ((π n).2 : ℝ) =
        (u.1 : ℝ) + (u.2 : ℝ) + (n : ℝ) := by
      exact_mod_cast hLevel n
    simp only [latticeNorm, abs_of_nonneg hFirstReal, abs_of_nonneg hSecondReal]
    linarith
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hNormTop : Tendsto (fun n : ℕ => latticeNorm (π n)) atTop atTop := by
    have hLinear := tendsto_atTop_add_const_left atTop
      ((u.1 : ℝ) + (u.2 : ℝ)) hNat
    have hLinear' : Tendsto
        (fun n : ℕ => (n : ℝ) + (u.1 : ℝ) + (u.2 : ℝ)) atTop atTop := by
      convert hLinear using 1
      ext n
      ring
    have hNormEq' : (fun n : ℕ =>
        (n : ℝ) + (u.1 : ℝ) + (u.2 : ℝ)) =ᶠ[atTop]
        fun n => latticeNorm (π n) := by
      filter_upwards [hNormEq] with n hn
      exact hn.symm
    exact Tendsto.congr' hNormEq' hLinear'
  -- The affine-over-linear ratio tends to its leading-coefficient ratio.
  have hLinearRatio : Tendsto
      (fun n : ℕ => ((n : ℝ) + (u.1 : ℝ) + (u.2 : ℝ)) / (n : ℝ))
      atTop (𝓝 1) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds
      ((u.1 : ℝ) + (u.2 : ℝ)) 0 1 (d := (1 : ℝ)) (by norm_num) using 1
    · ext n
      ring
    · norm_num
  have hNormRatio : Tendsto
      (fun n : ℕ => latticeNorm (π n) / (n : ℝ)) atTop (𝓝 1) := by
    have hEq : (fun n : ℕ => latticeNorm (π n) / (n : ℝ)) =ᶠ[atTop]
        fun n => ((n : ℝ) + (u.1 : ℝ) + (u.2 : ℝ)) / (n : ℝ) := by
      filter_upwards [hNormEq] with n hn
      rw [hn]
    exact Tendsto.congr' hEq.symm hLinearRatio
  refine ⟨hNormTop, ?_⟩
  intro η hη
  obtain ⟨φ, hNormalized, hφTop⟩ := MapClusterPt.exists_seq_tendsto hη
  have hScalar := hNormRatio.comp hφTop
  have hFirstNormalized : Tendsto
      (fun k : ℕ => (normalizedLatticePoint (π (φ k))).1)
      atTop (𝓝 η.1) :=
    continuous_fst.continuousAt.tendsto.comp hNormalized
  have hSecondNormalized : Tendsto
      (fun k : ℕ => (normalizedLatticePoint (π (φ k))).2)
      atTop (𝓝 η.2) :=
    continuous_snd.continuousAt.tendsto.comp hNormalized
  have hFirstEq : (fun k : ℕ => ((π (φ k)).1 : ℝ) / (φ k : ℝ)) =ᶠ[atTop]
      fun k => (latticeNorm (π (φ k)) / (φ k : ℝ)) *
        (normalizedLatticePoint (π (φ k))).1 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hNormTop.eventually_gt_atTop 0)
    filter_upwards [hφTop.eventually_ge_atTop N,
      hφTop.eventually_gt_atTop 0] with k hkN hk
    have hnorm : latticeNorm (π (φ k)) ≠ 0 := ne_of_gt (hN (φ k) hkN)
    have hkReal : (φ k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    simp only [normalizedLatticePoint]
    field_simp
  have hSecondEq : (fun k : ℕ => ((π (φ k)).2 : ℝ) / (φ k : ℝ)) =ᶠ[atTop]
      fun k => (latticeNorm (π (φ k)) / (φ k : ℝ)) *
        (normalizedLatticePoint (π (φ k))).2 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hNormTop.eventually_gt_atTop 0)
    filter_upwards [hφTop.eventually_ge_atTop N,
      hφTop.eventually_gt_atTop 0] with k hkN hk
    have hnorm : latticeNorm (π (φ k)) ≠ 0 := ne_of_gt (hN (φ k) hkN)
    have hkReal : (φ k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    simp only [normalizedLatticePoint]
    field_simp
  have hFirst : Tendsto
      (fun k : ℕ => ((π (φ k)).1 : ℝ) / (φ k : ℝ)) atTop (𝓝 η.1) := by
    exact Tendsto.congr' hFirstEq.symm (by simpa using hScalar.mul hFirstNormalized)
  have hSecond : Tendsto
      (fun k : ℕ => ((π (φ k)).2 : ℝ) / (φ k : ℝ)) atTop (𝓝 η.2) := by
    exact Tendsto.congr' hSecondEq.symm (by simpa using hScalar.mul hSecondNormalized)
  have hPair : Tendsto
      (fun k : ℕ => (((π (φ k)).1 : ℝ) / (φ k : ℝ),
        ((π (φ k)).2 : ℝ) / (φ k : ℝ))) atTop (𝓝 η) :=
    hFirst.prodMk_nhds hSecond
  change GeodesicGeometry.IsDirectedInto π (Subtype.val '' 𝒰[g, ξ]) at hDirected
  exact hDirected η (MapClusterPt.of_comp hφTop hPair.mapClusterPt)

private theorem eventually_ordered_first_coordinates
    (g : DifferentiableShape) (left right : Direction → Direction)
    (hFaceInterval : ∀ ξ : Direction,
      gFace g ξ = {η | (left ξ).val.1 ≤ η.val.1 ∧
        η.val.1 ≤ (right ξ).val.1})
    (u : Lattice) (ξ ζ : Direction) (γ ρ : ℕ → Lattice)
    (hγStart : γ 0 = u) (hρStart : ρ 0 = u)
    (hγRay : IsUpRightRay γ) (hρRay : IsUpRightRay ρ)
    (hγDirected : IsFaceDirectedRay g ξ γ)
    (hρDirected : IsFaceDirectedRay g ζ ρ)
    (hSeparated : (right ξ).val.1 < (left ζ).val.1) :
    ∀ᶠ n : ℕ in atTop, (γ n).1 ≤ (ρ n).1 := by
  -- Compact face intervals give a strict gap between the ray ratios.
  have hγBounds (η : Direction) (hη : η ∈ gFace g ξ) :
      ((left ξ).val.1 : ℝ) ≤ (η.val.1 : ℝ) ∧
        (η.val.1 : ℝ) ≤ (right ξ).val.1 := by
    have hη' : η ∈ {η | (left ξ).val.1 ≤ η.val.1 ∧
        η.val.1 ≤ (right ξ).val.1} := by
      rw [← hFaceInterval ξ]
      exact hη
    exact ⟨by exact_mod_cast hη'.1, by exact_mod_cast hη'.2⟩
  have hρBounds (η : Direction) (hη : η ∈ gFace g ζ) :
      ((left ζ).val.1 : ℝ) ≤ (η.val.1 : ℝ) ∧
        (η.val.1 : ℝ) ≤ (right ζ).val.1 := by
    have hη' : η ∈ {η | (left ζ).val.1 ≤ η.val.1 ∧
        η.val.1 ≤ (right ζ).val.1} := by
      rw [← hFaceInterval ζ]
      exact hη
    exact ⟨by exact_mod_cast hη'.1, by exact_mod_cast hη'.2⟩
  have hγDirected' :
      GeodesicGeometry.IsDirectedInto γ (Subtype.val '' gFace g ξ) := by
    change GeodesicGeometry.IsDirectedInto γ (Subtype.val '' 𝒰[g, ξ])
      at hγDirected
    simpa only [gFace] using hγDirected
  have hρDirected' :
      GeodesicGeometry.IsDirectedInto ρ (Subtype.val '' gFace g ζ) := by
    change GeodesicGeometry.IsDirectedInto ρ (Subtype.val '' 𝒰[g, ζ])
      at hρDirected
    simpa only [gFace] using hρDirected
  have hγRatio := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u γ hγStart hγRay (gFace g ξ) (left ξ) (right ξ) hγBounds hγDirected'
  have hρRatio := GeodesicGeometry.horizontal_ratio_bounds_of_isDirectedInto
    u ρ hρStart hρRay (gFace g ζ) (left ζ) (right ζ) hρBounds hρDirected'
  let a : ℕ → ℝ := fun n => (((γ n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)
  let b : ℕ → ℝ := fun n => (((ρ n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)
  have hγRatio' : (left ξ).val.1 ≤ liminf a atTop ∧
      limsup a atTop ≤ (right ξ).val.1 := by
    simpa only [a] using hγRatio
  have hρRatio' : (left ζ).val.1 ≤ liminf b atTop ∧
      limsup b atTop ≤ (right ζ).val.1 := by
    simpa only [b] using hρRatio
  have hγUnit := LPP.Busemann.ordinary_ray_normalized_cluster_bounds
    u γ hγStart hγRay
  have hρUnit := LPP.Busemann.ordinary_ray_normalized_cluster_bounds
    u ρ hρStart hρRay
  have haAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) a :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hγUnit.1 n).2)
  have hGapReal : ((right ξ).val.1 : ℝ) < ((left ζ).val.1 : ℝ) := by
    exact_mod_cast hSeparated
  -- A scalar strictly between the separated endpoints orders the two ratios.
  obtain ⟨t, hγt, htρ⟩ := exists_between hGapReal
  have hbBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) b :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hρUnit.1 n).1)
  have haLt : ∀ᶠ n : ℕ in atTop, a n < t :=
    eventually_lt_of_limsup_lt (hγRatio'.2.trans_lt hγt) haAbove
  have hbGt : ∀ᶠ n : ℕ in atTop, t < b n :=
    eventually_lt_of_lt_liminf (htρ.trans_le hρRatio'.1) hbBelow
  have hRatioOrder : ∀ᶠ n : ℕ in atTop, a n < b n := by
    filter_upwards [haLt, hbGt] with n hnγ hnρ
    exact hnγ.trans hnρ
  filter_upwards [hRatioOrder, eventually_gt_atTop (0 : ℕ)] with n hRatio hn
  have hnReal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMul := mul_lt_mul_of_pos_right hRatio hnReal
  have hReal : (((γ n).1 - u.1 : ℤ) : ℝ) <
      (((ρ n).1 - u.1 : ℤ) : ℝ) := by
    calc
      (((γ n).1 - u.1 : ℤ) : ℝ) =
          ((((γ n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)) * (n : ℝ) :=
            (div_mul_cancel₀ _ hnReal.ne').symm
      _ < ((((ρ n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)) * (n : ℝ) := hMul
      _ = (((ρ n).1 - u.1 : ℤ) : ℝ) := div_mul_cancel₀ _ hnReal.ne'
  have hInt : (γ n).1 - u.1 < (ρ n).1 - u.1 := by exact_mod_cast hReal
  omega

private theorem cocycle_order_of_eventual_first_order
    (ω : WeightEnvironment) (u : Lattice) (γ ρ : ℕ → Lattice)
    (Cγ Cρ : LatticeField)
    (hγStart : γ 0 = u) (hρStart : ρ 0 = u)
    (hγRay : IsUpRightRay γ) (hρRay : IsUpRightRay ρ)
    (hγSegments : hasMaximizingSegments ω γ)
    (hρSegments : hasMaximizingSegments ω ρ)
    (hγEscape₁ : Tendsto (fun n : ℕ => (γ n).1) atTop atTop)
    (hγEscape₂ : Tendsto (fun n : ℕ => (γ n).2) atTop atTop)
    (hρEscape₁ : Tendsto (fun n : ℕ => (ρ n).1) atTop atTop)
    (hρEscape₂ : Tendsto (fun n : ℕ => (ρ n).2) atTop atTop)
    (hγLimits : hasPassageDifferenceLimits ω γ Cγ)
    (hρLimits : hasPassageDifferenceLimits ω ρ Cρ)
    (hOrder : ∀ᶠ n : ℕ in atTop, (γ n).1 ≤ (ρ n).1) :
    cocycleSoutheastLE Cγ Cρ := by
  -- Eventual endpoint order gives the order of the passage-limit fields.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hOrder
  have hAligned : ∃ L : ℤ, u.1 + u.2 ≤ L ∧ u.1 + u.2 ≤ L ∧
      ∀ m n : ℕ, L ≤ u.1 + u.2 + (m : ℤ) →
        u.1 + u.2 + (m : ℤ) = u.1 + u.2 + (n : ℤ) →
          (γ m).1 ≤ (ρ n).1 ∧ (ρ n).2 ≤ (γ m).2 := by
    refine ⟨u.1 + u.2 + (N : ℤ), by omega, by omega, ?_⟩
    intro m n hm hlevel
    have hmn : m = n := by omega
    subst n
    have hmN : N ≤ m := by omega
    have hFirst := hN m hmN
    have hSame := LPP.Busemann.same_level_of_same_root_up_right_steps
      u γ ρ hγStart hρStart hγRay hρRay m
    exact ⟨hFirst, by omega⟩
  have hCompared := LPP.Busemann.geodesic_limit_fields_order_and_eq_of_coalescing
    ω u u γ ρ Cγ Cρ hγStart hρStart hγRay hρRay hγSegments hρSegments
    hγEscape₁ hγEscape₂ hρEscape₁ hρEscape₂ hγLimits hρLimits
  exact hCompared.1 hAligned

/-- Theorem 3.5(g): countably many fixed-direction barriers order the passage-limit field of
every ray directed into a separated face. -/
theorem exists_geodesic_busemann_barrier_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (barriers : ℕ → Direction) :
    ∃ left right : Direction → Direction, ∃ E : Set WeightEnvironment,
      (∀ ξ : Direction,
        IsCompact (gFace g ξ) ∧
          gFace g ξ = {η | (left ξ).val.1 ≤ η.val.1 ∧
            η.val.1 ≤ (right ξ).val.1} ∧
          (left ξ).val.1 ≤ ξ.val.1 ∧ ξ.val.1 ≤ (right ξ).val.1) ∧
      (∀ ξ ζ : Direction,
        gFace g ξ = gFace g ζ ∨ Disjoint (gFace g ξ) (gFace g ζ)) ∧
      (∀ ξ ζ : Direction,
        ((((directionTilt g ξ).1 ≤ (directionTilt g ζ).1 ∧
            (directionTilt g ζ).2 ≤ (directionTilt g ξ).2) ∧
          directionTilt g ξ ≠ directionTilt g ζ) ↔
          (right ξ).val.1 < (left ζ).val.1)) ∧
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ P.event ∧
      E ⊆ geodesicBusemannEvent μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ∧
      ∀ ω ∈ E, ∀ n : ℕ, ∀ ξ : Direction, ∀ u : Lattice,
        ∀ π : ℕ → Lattice, π ∈ 𝒢[ω,u] → IsFaceDirected g ξ π →
          (((right (barriers n)).val.1 < (left ξ).val.1) →
            cocycleSoutheastLE
              (fixedDirectionBusemann P (barriers n) ω)
              (geodesicBusemannVersion ω π)) ∧
          (((right ξ).val.1 < (left (barriers n)).val.1) →
            cocycleSoutheastLE
              (geodesicBusemannVersion ω π)
              (fixedDirectionBusemann P (barriers n) ω)) := by
  classical
  -- The gradient faces have compact endpoint intervals and are strictly separated.
  obtain ⟨faceLeft, faceRight, hFace, hDisjoint, hSeparation⟩ :=
    Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
  have hMoment : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- The selected-ray event is uniform over roots and all face directions.
  obtain ⟨Eselected, hSelectedMeas, hSelectedFull, _hSelectedShift,
      hSelectedSubset, hSelectedGeometry⟩ :=
    exists_selected_ray_geometry_event μ hμ hMoment g hShape P
  -- The separate A_π event gives the real passage limits for arbitrary rays.
  have hApiSpec := Proof.geodesicBusemannEvent_spec μ hμ hMoment
  -- Intersect the fixed-direction limit events over the assigned countable barriers.
  let fixedEvent : ℕ → Set WeightEnvironment := fun n =>
    Classical.choose
      (Proof.fixed_direction_busemann μ hμ hneg hpos g hShape P (barriers n)).2.2.2
  have hFixedSpec (n : ℕ) := Classical.choose_spec
    (Proof.fixed_direction_busemann μ hμ hneg hpos g hShape P (barriers n)).2.2.2
  let E : Set WeightEnvironment :=
    Eselected ∩ (geodesicBusemannEvent μ hμ hMoment ∩ ⋂ n, fixedEvent n)
  have hEMeas : MeasurableSet E := by
    exact hSelectedMeas.inter (hApiSpec.1.inter
      (MeasurableSet.iInter fun n => (hFixedSpec n).1))
  have hSelectedAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ Eselected :=
    (mem_ae_iff_prob_eq_one hSelectedMeas).2 hSelectedFull
  have hApiAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ω ∈ geodesicBusemannEvent μ hμ hMoment :=
    (mem_ae_iff_prob_eq_one hApiSpec.1).2 hApiSpec.2.1
  have hFixedAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
      ∀ n : ℕ, ω ∈ fixedEvent n := by
    apply ae_all_iff.mpr
    intro n
    exact (mem_ae_iff_prob_eq_one (hFixedSpec n).1).2
      (hFixedSpec n).2.2.1
  have hEAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ E := by
    filter_upwards [hSelectedAE, hApiAE, hFixedAE] with ω hSelected hApi hFixed
    simp only [E, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨hSelected, ⟨hApi, hFixed⟩⟩
  have hEFull : weightLaw μ E = 1 :=
    (mem_ae_iff_prob_eq_one hEMeas).mp hEAE
  refine ⟨faceLeft, faceRight, E, hFace, hDisjoint, hSeparation, hEMeas, hEFull,
    ?_, ?_, ?_⟩
  · intro ω hω
    exact hSelectedSubset hω.1
  · intro ω hω
    exact hω.2.1
  · intro ω hω n ξ u π hπ hπDirected
    have hωSelected : ω ∈ Eselected := hω.1
    have hωApi : ω ∈ geodesicBusemannEvent μ hμ hMoment := hω.2.1
    have hωFixed : ω ∈ fixedEvent n := (Set.mem_iInter.mp hω.2.2) n
    -- The characterization of A_π gives the ray's passage limits.
    change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
    rcases hπ with ⟨hπStart, hπRay, hπSegments⟩
    change IsFaceDirectedRay g ξ π at hπDirected
    have hπEscape := faceDirectedRay_coordinates_tendsto
      μ hμ hMoment g hShape ξ u π hπStart hπRay hπDirected
    have hπDomain : π ∈ geodesicBusemannDomain ω := by
      refine ⟨?_, hπEscape.1, hπEscape.2⟩
      change GeodesicGeometry.IsSemiInfiniteGeodesic ω (π 0) π
      rw [hπStart]
      exact ⟨hπStart, hπRay, hπSegments⟩
    let ωApi : GeodesicBusemannEnvironment μ hμ hMoment := ⟨ω, hωApi⟩
    let πApi : GeodesicBusemannRay ω := ⟨π, hπDomain⟩
    have hApiCharacterization := Proof.geodesicBusemann_characterization
      μ hμ hMoment ωApi πApi
    have hApiVersion := Proof.geodesicBusemannVersion_eq μ hμ hMoment ωApi πApi
    -- The selected exterior ray and its fixed process limits form the barrier.
    let ρ := selectedCocycleGeodesic
      (branchField P (barriers n) true ω) true u
    have hSelectedRays := hSelectedGeometry ω hωSelected (barriers n) u
    have hρGeometry : GeodesicGeometry.IsSemiInfiniteGeodesic ω u ρ :=
      hSelectedRays.2.1.1
    have hρDirected : IsFaceDirectedRay g (barriers n) ρ :=
      hSelectedRays.2.1.2
    rcases hρGeometry with ⟨hρStart, hρRay, hρSegments⟩
    have hρEscape := faceDirectedRay_coordinates_tendsto
      μ hμ hMoment g hShape (barriers n) u ρ hρStart hρRay hρDirected
    have hρSequence := face_directed_sequence_of_ray
      μ hμ hMoment g hShape (barriers n) u ρ hρStart hρRay hρDirected
    -- Name the barrier's own passage-limit field before identifying it.
    have hρDomain : ρ ∈ geodesicBusemannDomain ω := by
      refine ⟨?_, hρEscape.1, hρEscape.2⟩
      change GeodesicGeometry.IsSemiInfiniteGeodesic ω (ρ 0) ρ
      rw [hρStart]
      exact ⟨hρStart, hρRay, hρSegments⟩
    let ρApi : GeodesicBusemannRay ω := ⟨ρ, hρDomain⟩
    let Aγ := A[ωApi, ρApi]
    have hAγ := (Proof.geodesicBusemann_characterization
      μ hμ hMoment ωApi ρApi).1
    -- Compare the two actual ray fields before invoking fixed-direction limits.
    have hCompared :
        ((faceRight (barriers n)).val.1 < (faceLeft ξ).val.1 →
          cocycleSoutheastLE Aγ A[ωApi, πApi]) ∧
        ((faceRight ξ).val.1 < (faceLeft (barriers n)).val.1 →
          cocycleSoutheastLE A[ωApi, πApi] Aγ) := by
      constructor
      · intro hSeparated
        have hFirstOrder := eventually_ordered_first_coordinates
          g faceLeft faceRight (fun ζ => (hFace ζ).2.1) u (barriers n) ξ
          ρ π hρStart hπStart hρRay hπRay hρDirected hπDirected hSeparated
        have hCompared := cocycle_order_of_eventual_first_order ω u ρ π
          Aγ A[ωApi, πApi]
          hρStart hπStart hρRay hπRay hρSegments hπSegments
          hρEscape.1 hρEscape.2 hπEscape.1 hπEscape.2
          hAγ.1 hApiCharacterization.1.1 hFirstOrder
        exact hCompared
      · intro hSeparated
        have hFirstOrder := eventually_ordered_first_coordinates
          g faceLeft faceRight (fun ζ => (hFace ζ).2.1) u ξ (barriers n)
          π ρ hπStart hρStart hπRay hρRay hπDirected hρDirected hSeparated
        have hCompared := cocycle_order_of_eventual_first_order ω u π ρ
          A[ωApi, πApi] Aγ
          hπStart hρStart hπRay hρRay hπSegments hρSegments
          hπEscape.1 hπEscape.2 hρEscape.1 hρEscape.2
          hApiCharacterization.1.1 hAγ.1 hFirstOrder
        exact hCompared
    have hFixedProperties := (hFixedSpec n).2.2.2.2 ω hωFixed
    have hFixedLimits := hFixedProperties.2.2.2
    have hρLimits : hasPassageDifferenceLimits ω ρ
        (fixedDirectionBusemann P (barriers n) ω) := by
      intro x y N hx hy
      have hIndex : Tendsto (fun k : ℕ => N + k) atTop atTop := by
        simpa [Nat.add_comm] using (tendsto_add_atTop_nat N)
      have hTail := (hFixedLimits ρ hρSequence x y).comp hIndex
      have hReach (k : ℕ) :
          x ≤ ρ (N + k) ∧ y ≤ ρ (N + k) := by
        have hmono := hρRay.monotone (show N ≤ N + k by omega)
        exact ⟨le_trans hx hmono, le_trans hy hmono⟩
      have hEq : (fun k : ℕ =>
          lastPassage ω x (natDisplacement x (ρ (N + k))) -
            lastPassage ω y (natDisplacement y (ρ (N + k)))) =
          fun k => reachablePassageDifference ω x y (ρ (N + k)) := by
        funext k
        simp [reachablePassageDifference, orderedPassage, natDisplacement, hReach k]
      have hEqEvent : (fun k : ℕ => reachablePassageDifference ω x y
          (ρ (N + k))) =ᶠ[atTop] fun k =>
          lastPassage ω x (natDisplacement x (ρ (N + k))) -
            lastPassage ω y (natDisplacement y (ρ (N + k))) :=
        Filter.Eventually.of_forall fun k => congrFun hEq.symm k
      exact Tendsto.congr' hEqEvent hTail
    have hBarrierField : Aγ = fixedDirectionBusemann P (barriers n) ω := by
      -- Fixed-direction limits identify every pair of the same barrier field.
      funext x y
      obtain ⟨N, hx, hy⟩ : ∃ N, x ≤ ρ N ∧ y ≤ ρ N := by
        have hReach : ∀ᶠ k : ℕ in atTop, x ≤ ρ k ∧ y ≤ ρ k := by
          filter_upwards [hρEscape.1.eventually_ge_atTop (max x.1 y.1),
            hρEscape.2.eventually_ge_atTop (max x.2 y.2)] with k hk₁ hk₂
          exact ⟨⟨(le_max_left _ _).trans hk₁, (le_max_left _ _).trans hk₂⟩,
            ⟨(le_max_right _ _).trans hk₁, (le_max_right _ _).trans hk₂⟩⟩
        exact hReach.exists
      exact tendsto_nhds_unique (hAγ.1 x y N hx hy) (hρLimits x y N hx hy)
    rw [hBarrierField, ← hApiVersion] at hCompared
    exact hCompared

end LPP.NoThreeGeodesics
