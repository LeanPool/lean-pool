/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.FixedRayCocycleBounds
public import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictDirectionSequences
import LeanPool.LPPCommonDirection.Busemann.Process.NativeFullFamily
import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeGeometry
import LeanPool.LPPCommonDirection.Busemann.Process.FullEventCocycles
import LeanPool.LPPCommonDirection.Busemann.Process.WeakTiltContinuity
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeEndpointContinuity
import LeanPool.LPPCommonDirection.Busemann.Geometry.ExtremeTiltContinuity
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Passing fixed-ray bounds through two limits

Countably many fixed-ray estimates hold on one measurable event. Two successive support-tilt
limits then give the comparison bounds used in Theorem 3.4 of arXiv:1510.00860v2.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann

/-- Countably many right and left fixed-ray estimates hold together on
one measurable full subset of the original process event. Each estimate still
quantifies all starts, terminal sequences approaching its fixed ray, and edges. -/
theorem exists_common_fixed_ray_bounds_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (hBminus : ∀ h : SupportTilt g,
      isShiftCovariantCocycle P processShift (Bminus h) ∧
      recoversWeightMapAE P processEnvironment (Bminus h))
    (hBplus : ∀ h : SupportTilt g,
      isShiftCovariantCocycle P processShift (Bplus h) ∧
      recoversWeightMapAE P processEnvironment (Bplus h))
    (hIntMinus : ∀ h : SupportTilt g, ∀ x y, Integrable (Bminus h x y) P)
    (hIntPlus : ∀ h : SupportTilt g, ∀ x y, Integrable (Bplus h x y) P)
    (hMeanMinus : ∀ h : SupportTilt g, ∀ i : Fin 2,
      (∫ s, Bminus h 0 (finiteEdgeStep i) s ∂P) = -finiteTiltCoordinate h.val i)
    (hMeanPlus : ∀ h : SupportTilt g, ∀ i : Fin 2,
      (∫ s, Bplus h 0 (finiteEdgeStep i) s ∂P) = -finiteTiltCoordinate h.val i)
    (hL hR : InteriorDirection → SupportTilt g)
    (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
    (hExtreme : ∀ ξ : InteriorDirection,
      SupportsAt g ξ (hL ξ).val ∧ SupportsAt g ξ (hR ξ).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1)
    (hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
        (leftEndpoint ξ).val.1 ≤ η.val.1 ∧
          η.val.1 ≤ (rightEndpoint ξ).val.1)
    (C : Set ProcessSample) (hCMeas : MeasurableSet C) (hCProb : P C = 1)
    (q p : ℕ → InteriorDirection)
    (t u : ℕ → ℕ → InteriorDirection)
    (ht : ∀ j k, (rightEndpoint (q j)).val.1 < (t j k).val.1)
    (hu : ∀ j k, (u j k).val.1 < (leftEndpoint (p j)).val.1) :
    ∃ E : Set ProcessSample, MeasurableSet E ∧ E ⊆ C ∧ P E = 1 ∧
      ∀ s ∈ E, ∀ j k,
        (∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
          approachesFaceInterval v (q j) (q j) → ∀ i : Fin 2,
          ∃ (N : ℕ)
            (hreach : ∀ n, N ≤ n →
              x ≤ latticeEndpoint (v n) ∧
                x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
            if i = 0 then
              (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) ≤
                liminf (fun n : {m : ℕ // N ≤ m} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
            else
              limsup (fun n : {m : ℕ // N ≤ m} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
                (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal)) ∧
        (∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
          approachesFaceInterval v (p j) (p j) → ∀ i : Fin 2,
          ∃ (N : ℕ)
            (hreach : ∀ n, N ≤ n →
              x ≤ latticeEndpoint (v n) ∧
                x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
            if i = 0 then
              limsup (fun n : {m : ℕ // N ≤ m} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
                (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal)
            else
              (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal) ≤
                liminf (fun n : {m : ℕ // N ≤ m} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop)
                    := by
  have hCAE : ∀ᵐ s ∂P, s ∈ C :=
    (mem_ae_iff_prob_eq_one hCMeas).mpr hCProb
  have hRight : ∀ᵐ s ∂P, ∀ j k,
      ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
        approachesFaceInterval v (q j) (q j) → ∀ i : Fin 2,
        ∃ (N : ℕ)
          (hreach : ∀ n, N ≤ n →
            x ≤ latticeEndpoint (v n) ∧
              x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
          if i = 0 then
            (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) ≤
              liminf (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
          else
            limsup (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
              (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    exact ae_fixed_right_ray_bounds_of_remote_extreme_support
      μ hμ hmoment P hMarginal hShift g hg Bplus hBplus hIntPlus hMeanPlus
      hL hR leftEndpoint rightEndpoint hExtreme hInterval (q j) (t j k) (ht j k)
  have hLeft : ∀ᵐ s ∂P, ∀ j k,
      ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
        approachesFaceInterval v (p j) (p j) → ∀ i : Fin 2,
        ∃ (N : ℕ)
          (hreach : ∀ n, N ≤ n →
            x ≤ latticeEndpoint (v n) ∧
              x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
          if i = 0 then
            limsup (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
              (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal)
          else
            (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal) ≤
              liminf (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop :=
                  by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    exact ae_fixed_left_ray_bounds_of_remote_extreme_support
      μ hμ hmoment P hMarginal hShift g hg Bminus hBminus hIntMinus hMeanMinus
      hL hR leftEndpoint rightEndpoint hExtreme hInterval (p j) (u j k) (hu j k)
  have hCommon : ∀ᵐ s ∂P, s ∈ C ∧ ∀ j k,
      (∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
        approachesFaceInterval v (q j) (q j) → ∀ i : Fin 2,
        ∃ (N : ℕ)
          (hreach : ∀ n, N ≤ n →
            x ≤ latticeEndpoint (v n) ∧
              x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
          if i = 0 then
            (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal) ≤
              liminf (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
          else
            limsup (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
              (Bplus (hR (t j k)) x (x + finiteEdgeStep i) s : EReal)) ∧
      (∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
        approachesFaceInterval v (p j) (p j) → ∀ i : Fin 2,
        ∃ (N : ℕ)
          (hreach : ∀ n, N ≤ n →
            x ≤ latticeEndpoint (v n) ∧
              x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
          if i = 0 then
            limsup (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
              (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal)
          else
            (Bminus (hL (u j k)) x (x + finiteEdgeStep i) s : EReal) ≤
              liminf (fun n : {m : ℕ // N ≤ m} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop)
                  := by
    filter_upwards [hCAE, hRight, hLeft] with s hs hr hl
    exact ⟨hs, fun j k => ⟨hr j k, hl j k⟩⟩
  obtain ⟨E, hEae, hEmeas, hEprop⟩ := hCommon.exists_measurable_mem
  refine ⟨E, hEmeas, ?_, (mem_ae_iff_prob_eq_one hEmeas).mp hEae, ?_⟩
  · intro s hs
    exact (hEprop s hs).1
  · intro s hs j k
    exact (hEprop s hs).2 j k

/-- The right remote and outward support sequences give both real cocycle
limits needed to pass lower horizontal and upper vertical ray bounds. -/
theorem right_two_level_continuity
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (s : ProcessSample)
    (hLower : ∀ h : SupportTilt g, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g,
        (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s)))
    (hUpper : ∀ h : SupportTilt g, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g,
        (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bplus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bplus h x y s)))
    (hL hR : InteriorDirection → SupportTilt g)
    (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
    (hExtreme : ∀ ξ : InteriorDirection,
      SupportsAt g ξ (hL ξ).val ∧ SupportsAt g ξ (hR ξ).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1)
    (hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
        (leftEndpoint ξ).val.1 ≤ η.val.1 ∧
          η.val.1 ≤ (rightEndpoint ξ).val.1)
    (ξ : InteriorDirection) (q : ℕ → InteriorDirection)
    (hqside : ∀ j, (rightEndpoint ξ).val.1 < (q j).val.1)
    (hqlim : Tendsto q atTop (𝓝 (rightEndpoint ξ)))
    (t : ℕ → ℕ → InteriorDirection)
    (htside : ∀ j k, (rightEndpoint (q j)).val.1 < (t j k).val.1)
    (htlim : ∀ j, Tendsto (t j) atTop (𝓝 (rightEndpoint (q j))))
    (x y : Lattice) :
    (∀ j, Tendsto (fun k => Bplus (hR (t j k)) x y s) atTop
      (𝓝 (Bplus (hR (rightEndpoint (q j))) x y s))) ∧
    Tendsto (fun j => Bplus (hR (rightEndpoint (q j))) x y s) atTop
      (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) x y s)) := by
  obtain ⟨hgcont, hhom, hconc⟩ :=
    expected_rate_shape_geometry_of_absolute_moment μ g hmoment hg
  have hWeak := (weak_tilt_continuity_of_strict_sides
    μ hμ hmoment g hg Bminus Bplus s hLower hUpper).2
  have hInner (j : ℕ) :
      Tendsto (fun k => Bplus (hR (t j k)) x y s) atTop
        (𝓝 (Bplus (hR (rightEndpoint (q j))) x y s)) := by
    have htilt := extreme_right_tilt_tendsto_of_tendsto_from_right
      g hgcont hconc hhom hL hR hExtreme (rightEndpoint (q j)) (t j)
      (fun k => by exact_mod_cast (htside j k).le) (htlim j)
    have horder (k : ℕ) :
        (hR (rightEndpoint (q j))).val.1 ≤ (hR (t j k)).val.1 :=
      support_first_coord_le_of_direction_lt g hhom
        (rightEndpoint (q j)) (t j k)
        (hR (rightEndpoint (q j))) (hR (t j k))
        (by exact_mod_cast htside j k)
        (hExtreme (rightEndpoint (q j))).2.1 (hExtreme (t j k)).2.1
    exact hWeak (hR (rightEndpoint (q j))) x y
      (fun k => hR (t j k)) horder htilt
  have hEndpoint := tendsto_rightEndpoint_of_tendsto_from_right
    g hgcont hconc hhom hL hR leftEndpoint rightEndpoint hExtreme hInterval
    (rightEndpoint ξ) q hqlim (fun j => by exact_mod_cast (hqside j).le)
  have hEndpointOrder (j : ℕ) :
      (rightEndpoint (rightEndpoint ξ)).val.1 ≤ (rightEndpoint (q j)).val.1 :=
    (extreme_endpoints_mono g hhom hL hR leftEndpoint rightEndpoint
      hExtreme hInterval (rightEndpoint ξ) (q j)
      (hqside j).le).2
  have htilt := extreme_right_tilt_tendsto_of_tendsto_from_right
    g hgcont hconc hhom hL hR hExtreme
    (rightEndpoint (rightEndpoint ξ))
    (fun j => rightEndpoint (q j))
    (fun j => by exact_mod_cast hEndpointOrder j) hEndpoint
  have horder (j : ℕ) :
      (hR (rightEndpoint (rightEndpoint ξ))).val.1 ≤
        (hR (rightEndpoint (q j))).val.1 := by
    by_cases heq : rightEndpoint (rightEndpoint ξ) = rightEndpoint (q j)
    · simp only [heq, le_refl]
    · have hstrict : ((rightEndpoint (rightEndpoint ξ)).val.1 : ℝ) <
          ((rightEndpoint (q j)).val.1 : ℝ) := by
        have hle : ((rightEndpoint (rightEndpoint ξ)).val.1 : ℝ) ≤
          ((rightEndpoint (q j)).val.1 : ℝ) := by exact_mod_cast hEndpointOrder j
        exact lt_of_le_of_ne hle (by
          intro hh
          have hdir : rightEndpoint (rightEndpoint ξ) = rightEndpoint (q j) := by
            apply Subtype.ext
            apply Prod.ext
            · exact NNReal.coe_injective hh
            · have hsum1 := (rightEndpoint (rightEndpoint ξ)).property.2.2
              have hsum2 := (rightEndpoint (q j)).property.2.2
              exact NNReal.coe_injective (by linarith only [hsum1, hsum2, hh])
          exact heq hdir)
      exact support_first_coord_le_of_direction_lt g hhom
        (rightEndpoint (rightEndpoint ξ)) (rightEndpoint (q j))
        (hR (rightEndpoint (rightEndpoint ξ))) (hR (rightEndpoint (q j)))
        hstrict (hExtreme (rightEndpoint (rightEndpoint ξ))).2.1
        (hExtreme (rightEndpoint (q j))).2.1
  exact ⟨hInner, hWeak (hR (rightEndpoint (rightEndpoint ξ))) x y
    (fun j => hR (rightEndpoint (q j))) horder htilt⟩

/-- The left remote and outward support sequences give both real cocycle
limits needed to pass upper horizontal and lower vertical ray bounds. -/
theorem left_two_level_continuity
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (s : ProcessSample)
    (hLower : ∀ h : SupportTilt g, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g,
        (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s)))
    (hUpper : ∀ h : SupportTilt g, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g,
        (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bplus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bplus h x y s)))
    (hL hR : InteriorDirection → SupportTilt g)
    (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
    (hExtreme : ∀ ξ : InteriorDirection,
      SupportsAt g ξ (hL ξ).val ∧ SupportsAt g ξ (hR ξ).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1)
    (hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
        (leftEndpoint ξ).val.1 ≤ η.val.1 ∧
          η.val.1 ≤ (rightEndpoint ξ).val.1)
    (ξ : InteriorDirection) (p : ℕ → InteriorDirection)
    (hpside : ∀ j, (p j).val.1 < (leftEndpoint ξ).val.1)
    (hplim : Tendsto p atTop (𝓝 (leftEndpoint ξ)))
    (u : ℕ → ℕ → InteriorDirection)
    (huside : ∀ j k, (u j k).val.1 < (leftEndpoint (p j)).val.1)
    (hulim : ∀ j, Tendsto (u j) atTop (𝓝 (leftEndpoint (p j))))
    (x y : Lattice) :
    (∀ j, Tendsto (fun k => Bminus (hL (u j k)) x y s) atTop
      (𝓝 (Bminus (hL (leftEndpoint (p j))) x y s))) ∧
    Tendsto (fun j => Bminus (hL (leftEndpoint (p j))) x y s) atTop
      (𝓝 (Bminus (hL (leftEndpoint (leftEndpoint ξ))) x y s)) := by
  obtain ⟨hgcont, hhom, hconc⟩ :=
    expected_rate_shape_geometry_of_absolute_moment μ g hmoment hg
  have hWeak := (weak_tilt_continuity_of_strict_sides
    μ hμ hmoment g hg Bminus Bplus s hLower hUpper).1
  have hInner (j : ℕ) :
      Tendsto (fun k => Bminus (hL (u j k)) x y s) atTop
        (𝓝 (Bminus (hL (leftEndpoint (p j))) x y s)) := by
    have htilt := extreme_left_tilt_tendsto_of_tendsto_from_left
      g hgcont hconc hhom hL hR hExtreme (leftEndpoint (p j)) (u j)
      (fun k => by exact_mod_cast (huside j k).le) (hulim j)
    have horder (k : ℕ) :
        (hL (u j k)).val.1 ≤ (hL (leftEndpoint (p j))).val.1 :=
      support_first_coord_le_of_direction_lt g hhom
        (u j k) (leftEndpoint (p j))
        (hL (u j k)) (hL (leftEndpoint (p j)))
        (by exact_mod_cast huside j k)
        (hExtreme (u j k)).1 (hExtreme (leftEndpoint (p j))).1
    exact hWeak (hL (leftEndpoint (p j))) x y
      (fun k => hL (u j k)) horder htilt
  have hEndpoint := tendsto_leftEndpoint_of_tendsto_from_left
    g hgcont hconc hhom hL hR leftEndpoint rightEndpoint hExtreme hInterval
    (leftEndpoint ξ) p hplim (fun j => by exact_mod_cast (hpside j).le)
  have hEndpointOrder (j : ℕ) :
      (leftEndpoint (p j)).val.1 ≤ (leftEndpoint (leftEndpoint ξ)).val.1 :=
    (extreme_endpoints_mono g hhom hL hR leftEndpoint rightEndpoint
      hExtreme hInterval (p j) (leftEndpoint ξ)
      (hpside j).le).1
  have htilt := extreme_left_tilt_tendsto_of_tendsto_from_left
    g hgcont hconc hhom hL hR hExtreme
    (leftEndpoint (leftEndpoint ξ))
    (fun j => leftEndpoint (p j))
    (fun j => by exact_mod_cast hEndpointOrder j) hEndpoint
  have horder (j : ℕ) :
      (hL (leftEndpoint (p j))).val.1 ≤
        (hL (leftEndpoint (leftEndpoint ξ))).val.1 := by
    by_cases heq : leftEndpoint (p j) = leftEndpoint (leftEndpoint ξ)
    · simp only [heq, le_refl]
    · have hstrict : ((leftEndpoint (p j)).val.1 : ℝ) <
          ((leftEndpoint (leftEndpoint ξ)).val.1 : ℝ) := by
        have hle : ((leftEndpoint (p j)).val.1 : ℝ) ≤
          ((leftEndpoint (leftEndpoint ξ)).val.1 : ℝ) := by exact_mod_cast hEndpointOrder j
        exact lt_of_le_of_ne hle (by
          intro hh
          have hdir : leftEndpoint (p j) = leftEndpoint (leftEndpoint ξ) := by
            apply Subtype.ext
            apply Prod.ext
            · exact NNReal.coe_injective hh
            · have hsum1 := (leftEndpoint (p j)).property.2.2
              have hsum2 := (leftEndpoint (leftEndpoint ξ)).property.2.2
              exact NNReal.coe_injective (by linarith only [hsum1, hsum2, hh])
          exact heq hdir)
      exact support_first_coord_le_of_direction_lt g hhom
        (leftEndpoint (p j)) (leftEndpoint (leftEndpoint ξ))
        (hL (leftEndpoint (p j))) (hL (leftEndpoint (leftEndpoint ξ)))
        hstrict (hExtreme (leftEndpoint (p j))).1
        (hExtreme (leftEndpoint (leftEndpoint ξ))).1
  exact ⟨hInner, hWeak (hL (leftEndpoint (leftEndpoint ξ))) x y
    (fun j => hL (leftEndpoint (p j))) horder htilt⟩

end LPP.Busemann
