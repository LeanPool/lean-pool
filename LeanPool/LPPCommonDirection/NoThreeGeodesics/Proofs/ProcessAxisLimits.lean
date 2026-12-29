/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Process.NativeBoundaryEdgeLimits
import LeanPool.LPPCommonDirection.Busemann.Geometry.BoundarySupportMeans
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ComparisonCocycleIdentification
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-!
# Axis limits of the Busemann process

Boundary limits along ordered interior directions are identified with the canonical process
branches. Process order and recovery extend them to arbitrary approaches to either axis, proving
Theorem 3.5(d) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private theorem measurable_process_edge_tendsto
    (f : ℕ → WeightEnvironment → ℝ) (hf : ∀ n, Measurable (f n))
    (v : WeightEnvironment → ℝ) (hv : Measurable v) :
    MeasurableSet {ω | Tendsto (fun n => f n ω) atTop (𝓝 (v ω))} :=
  measurableSet_tendsto_fun hf hv

private theorem measurable_process_edge_tendsto_atTop
    (f : ℕ → WeightEnvironment → ℝ) (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | Tendsto (fun n => f n ω) atTop atTop} :=
  measurableSet_tendsto (atTop : Filter ℝ) hf

private def processDenseAxisLimits
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ξE ξN : ℕ → Direction) : Set WeightEnvironment :=
  {ω |
    Tendsto (fun n => P.plus (ξE n) ω 0 e₁) atTop (𝓝 (ω 0)) ∧
    Tendsto (fun n => P.plus (ξE n) ω 0 e₂) atTop atTop ∧
    Tendsto (fun n => P.plus (ξN n) ω 0 e₂) atTop (𝓝 (ω 0)) ∧
    Tendsto (fun n => P.plus (ξN n) ω 0 e₁) atTop atTop}

private theorem measurable_process_dense_axis_limits
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ξE ξN : ℕ → Direction) :
    MeasurableSet (processDenseAxisLimits P ξE ξN) := by
  have hMeas (ξ : Direction) (e : Lattice) :
      Measurable (fun ω => P.plus ξ ω 0 e) :=
    measurable_branchField_fixed P ξ true 0 e
  exact (measurable_process_edge_tendsto _ (fun n => hMeas (ξE n) e₁)
    (fun ω => ω 0) (measurable_pi_apply 0)).inter
      ((measurable_process_edge_tendsto_atTop _ (fun n => hMeas (ξE n) e₂)).inter
        ((measurable_process_edge_tendsto _ (fun n => hMeas (ξN n) e₂)
          (fun ω => ω 0) (measurable_pi_apply 0)).inter
            (measurable_process_edge_tendsto_atTop _ (fun n => hMeas (ξN n) e₁))))

private theorem first_coordinate_tendsto_approach (q : Quadrant) :
    Tendsto (fun ξ : Direction => (ξ.val.1 : ℝ)) (approachDirection q)
      (𝓝 (q.1 : ℝ)) := by
  change Tendsto (fun ξ : Direction => (ξ.val.1 : ℝ))
    (Filter.comap (fun ξ : Direction => ξ.val) (𝓝 q)) (𝓝 (q.1 : ℝ))
  exact ((NNReal.continuous_coe.comp continuous_fst).continuousAt.tendsto).comp
    tendsto_comap

private theorem process_edge_ge_weight
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ω : WeightEnvironment) (hω : ω ∈ P.event)
    (ξ : Direction) (plusBranch : Bool) (x : Lattice) (e : Lattice)
    (he : e = e₁ ∨ e = e₂) :
    ω x ≤ branchField P ξ plusBranch ω x (x + e) := by
  have hRecovery := P.cocycles_on_event ω hω ξ
  cases plusBranch with
  | false =>
      have hrec : recoversEnvironment ω (P.minus ξ ω) := hRecovery.2.1
      rw [← hrec x]
      rcases he with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  | true =>
      have hrec : recoversEnvironment ω (P.plus ξ ω) := hRecovery.2.2.2
      rw [← hrec x]
      rcases he with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _

private theorem process_axis_limits_from_dense_order
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (ω : WeightEnvironment) (hω : ω ∈ P.event)
    (ξE ξN : ℕ → Direction)
    (hDense : ∀ x : Lattice,
      Tendsto (fun n => P.plus (ξE n) ω x (x + e₁)) atTop (𝓝 (ω x)) ∧
      Tendsto (fun n => P.plus (ξE n) ω x (x + e₂)) atTop atTop ∧
      Tendsto (fun n => P.plus (ξN n) ω x (x + e₂)) atTop (𝓝 (ω x)) ∧
      Tendsto (fun n => P.plus (ξN n) ω x (x + e₁)) atTop atTop)
    (hOrder : ∀ ξ : Direction,
      cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω) ∧
      ∀ ζ : Direction, (ξ.val.1 : ℝ) < (ζ.val.1 : ℝ) →
        cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω))
    (x : Lattice) (plusBranch : Bool) :
    let B : Direction → LatticeField := fun ξ => branchField P ξ plusBranch ω
    (Tendsto (fun ξ => B ξ x (x + e₁)) (approachDirection (1, 0)) (𝓝 (ω x))) ∧
    (Tendsto (fun ξ => B ξ x (x + e₂)) (approachDirection (1, 0)) atTop) ∧
    (Tendsto (fun ξ => B ξ x (x + e₂)) (approachDirection (0, 1)) (𝓝 (ω x))) ∧
    (Tendsto (fun ξ => B ξ x (x + e₁)) (approachDirection (0, 1)) atTop) := by
  classical
  dsimp only
  have hEastCoord := first_coordinate_tendsto_approach (1, 0)
  have hNorthCoord := first_coordinate_tendsto_approach (0, 1)
  have hDenseEPlus := (hDense x).1
  have hDenseENPlus := (hDense x).2.1
  have hDenseNPlus := (hDense x).2.2.1
  have hDenseNEPlus := (hDense x).2.2.2
  have hWithinEast (ξ : Direction) :
      P.plus ξ ω x (x + e₁) ≤ P.minus ξ ω x (x + e₁) :=
    (hOrder ξ).1 x |>.1
  have hWithinNorth (ξ : Direction) :
      P.minus ξ ω x (x + e₂) ≤ P.plus ξ ω x (x + e₂) :=
    (hOrder ξ).1 x |>.2
  have hEastLower (ξ : Direction) :
      ω x ≤ branchField P ξ plusBranch ω x (x + e₁) :=
    process_edge_ge_weight P ω hω ξ plusBranch x e₁ (Or.inl rfl)
  have hNorthLower (ξ : Direction) :
      ω x ≤ branchField P ξ plusBranch ω x (x + e₂) :=
    process_edge_ge_weight P ω hω ξ plusBranch x e₂ (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun ξ => lt_of_lt_of_le ha (hEastLower ξ)
    · intro b hb
      obtain ⟨n, hn⟩ := (hDenseEPlus.eventually (Iio_mem_nhds hb)).exists
      have hCoord : (ξE n).val.1 < 1 := by
        have hpos : 0 < ((ξE n).val.2 : ℝ) := by exact_mod_cast (ξE n).property.2.1
        have hsum := (ξE n).property.2.2
        linarith only [hpos, hsum]
      filter_upwards [hEastCoord.eventually (Ioi_mem_nhds hCoord)] with ξ hξ
      have hCross := ((hOrder (ξE n)).2 ξ hξ) x
      have hUpper : branchField P ξ plusBranch ω x (x + e₁) ≤
          P.plus (ξE n) ω x (x + e₁) := by
        cases plusBranch with
        | false => exact hCross.1
        | true => exact (hWithinEast ξ).trans hCross.1
      exact lt_of_le_of_lt hUpper hn
  · apply tendsto_atTop.mpr
    intro K
    obtain ⟨n, hn⟩ := (hDenseENPlus.eventually (Ioi_mem_atTop K)).exists
    have hCoord : (ξE n).val.1 < 1 := by
      have hpos : 0 < ((ξE n).val.2 : ℝ) := by exact_mod_cast (ξE n).property.2.1
      have hsum := (ξE n).property.2.2
      linarith only [hpos, hsum]
    filter_upwards [hEastCoord.eventually (Ioi_mem_nhds hCoord)] with ξ hξ
    have hCross := ((hOrder (ξE n)).2 ξ hξ) x
    have hLower : P.plus (ξE n) ω x (x + e₂) ≤
        branchField P ξ plusBranch ω x (x + e₂) := by
      cases plusBranch with
      | false => exact hCross.2
      | true => exact hCross.2.trans (hWithinNorth ξ)
    exact le_of_lt (lt_of_lt_of_le hn hLower)
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun ξ => lt_of_lt_of_le ha (hNorthLower ξ)
    · intro b hb
      obtain ⟨n, hn⟩ := (hDenseNPlus.eventually (Iio_mem_nhds hb)).exists
      have hCoord : 0 < (ξN n).val.1 := by
        have hpos : 0 < ((ξN n).val.1 : ℝ) := by exact_mod_cast (ξN n).property.1
        exact hpos
      filter_upwards [hNorthCoord.eventually (Iio_mem_nhds hCoord)] with ξ hξ
      have hCross := ((hOrder ξ).2 (ξN n) hξ) x
      have hUpper : branchField P ξ plusBranch ω x (x + e₂) ≤
          P.plus (ξN n) ω x (x + e₂) := by
        cases plusBranch with
        | false => exact (hWithinNorth ξ).trans (hCross.2.trans (hWithinNorth (ξN n)))
        | true => exact hCross.2.trans (hWithinNorth (ξN n))
      exact lt_of_le_of_lt hUpper hn
  · apply tendsto_atTop.mpr
    intro K
    obtain ⟨n, hn⟩ := (hDenseNEPlus.eventually (Ioi_mem_atTop K)).exists
    have hCoord : 0 < (ξN n).val.1 := by
      exact_mod_cast (ξN n).property.1
    filter_upwards [hNorthCoord.eventually (Iio_mem_nhds hCoord)] with ξ hξ
    have hCross := ((hOrder ξ).2 (ξN n) hξ) x
    have hLower : P.plus (ξN n) ω x (x + e₁) ≤
        branchField P ξ plusBranch ω x (x + e₁) := by
      cases plusBranch with
      | false => exact (hWithinEast (ξN n)).trans (hCross.1.trans (hWithinEast ξ))
      | true => exact (hWithinEast (ξN n)).trans hCross.1
    exact le_of_lt (lt_of_lt_of_le hn hLower)


/--
One measurable full event carries the four branch edge limits at every site for a given process,
Theorem 3.5(d).
-/
theorem exists_process_axis_limit_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧ E ⊆ P.event ∧
      ∀ ω ∈ E, ∀ (x : Lattice) (plusBranch : Bool),
        let B : Direction → LatticeField :=
          fun ξ => if plusBranch then P.plus ξ ω else P.minus ξ ω
        (Tendsto (fun ξ => B ξ x (x + e₁)) (approachDirection (1, 0)) (𝓝 (ω x))) ∧
        (Tendsto (fun ξ => B ξ x (x + e₂)) (approachDirection (1, 0)) atTop) ∧
        (Tendsto (fun ξ => B ξ x (x + e₂)) (approachDirection (0, 1)) (𝓝 (ω x))) ∧
        (Tendsto (fun ξ => B ξ x (x + e₁)) (approachDirection (0, 1)) atTop) := by
  classical
  -- The boundary estimates give two ordered direction sequences and their four edge limits.
  obtain ⟨gNative, Q, Bminus, Bplus, C, hNativeRate, hQ, hMarginal, hShift,
    hMeasMinus, hMeasPlus, hBackward, hInt, hMeans, hCMeas, hCProb, _hCShift,
    hOnC, hRec, _hWithin, _hCross, hBelow, hAbove, _hEqual, _hFixed, hBoundary⟩ :=
    LPP.Busemann.exists_native_full_family_with_boundary_edge_limits μ hμ hmoment
  have : IsProbabilityMeasure Q := ⟨hQ⟩
  have hRate : LPPDifferentiability.IsExpectedRateShape μ g.val :=
    LPP.GeodesicGeometry.expected_rate_shape_of_shape_function μ hmoment g.val hShape
  have hShapeEq : gNative = g.val :=
    LPPDifferentiability.isExpectedRateShape_unique μ hNativeRate hRate
  subst gNative
  obtain ⟨ξE, ξN, hE, hN, _hEOrder, _hNOrder, hSupport, hELimit, hNLimit,
      _hMeanE, _hMeanN⟩ :=
    LPP.Busemann.exists_ordered_boundary_contacts μ hmoment g.val hRate
  -- Identify the comparison fields with the canonical process branches.
  have hIdent := comparison_family_eq_canonical
    (μ := μ) hμ hmoment hShape P Q Bminus Bplus hMarginal hShift
    hMeasMinus hMeasPlus hBackward hInt
    (fun h => ⟨(hMeans h 0).1, (hMeans h 0).2.1,
      (hMeans h 0).2.2.1, (hMeans h 0).2.2.2⟩)
    C hCMeas hCProb hOnC hRec hBelow hAbove
  let Edense := processDenseAxisLimits P ξE ξN
  have hDenseMeas : MeasurableSet Edense :=
    measurable_process_dense_axis_limits P ξE ξN
  have hDenseAE : ∀ᵐ s ∂Q, processEnvironment s ∈ Edense := by
    have hCAE : ∀ᵐ s ∂Q, s ∈ C :=
      (mem_ae_iff_prob_eq_one hCMeas).2 hCProb
    filter_upwards [hCAE, hIdent] with s hs hId
    have hRawE := hBoundary s hs 0 Bplus (Or.inr rfl) ξE hE
      (fun n => (hSupport n).1)
    have hRawN := hBoundary s hs 0 Bplus (Or.inr rfl) ξN hN
      (fun n => (hSupport n).2)
    have hEastE (n : ℕ) := (hId (ξE n) (hE n) (hSupport n).1 0 e₁).2
    have hNorthE (n : ℕ) := (hId (ξE n) (hE n) (hSupport n).1 0 e₂).2
    have hNorthN (n : ℕ) := (hId (ξN n) (hN n) (hSupport n).2 0 e₂).2
    have hEastN (n : ℕ) := (hId (ξN n) (hN n) (hSupport n).2 0 e₁).2
    exact ⟨(by simpa only [zero_add] using
        ((hRawE.1 hELimit).1).congr' (Eventually.of_forall hEastE)),
      (by simpa only [zero_add] using
        ((hRawE.1 hELimit).2).congr' (Eventually.of_forall hNorthE)),
      (by simpa only [zero_add] using
        ((hRawN.2 hNLimit).1).congr' (Eventually.of_forall hNorthN)),
      (by simpa only [zero_add] using
        ((hRawN.2 hNLimit).2).congr' (Eventually.of_forall hEastN))⟩
  have hDenseFull : weightLaw μ Edense = 1 := by
    have hPreMeas : MeasurableSet (processEnvironment ⁻¹' Edense) :=
      hDenseMeas.preimage measurable_fst
    have hPreFull : Q (processEnvironment ⁻¹' Edense) = 1 :=
      (mem_ae_iff_prob_eq_one hPreMeas).mp hDenseAE
    calc
      weightLaw μ Edense = (Q.map processEnvironment) Edense := by
        rw [hMarginal]
      _ = Q (processEnvironment ⁻¹' Edense) :=
        Measure.map_apply measurable_fst hDenseMeas
      _ = 1 := hPreFull
  obtain ⟨Eorder, hOrderMeas, hOrderFull, _hOrderInv, hOrderSubset,
    hOrder, _hFaceConst, _hFaceSigns⟩ :=
    exists_process_order_event μ hμ hmoment g hShape P
  -- Covariance extends the plus-branch limits at the origin to every site on the invariant core.
  have hIntersectionAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Edense ∩ Eorder := by
    filter_upwards [(mem_ae_iff_prob_eq_one hDenseMeas).2 hDenseFull,
      (mem_ae_iff_prob_eq_one hOrderMeas).2 hOrderFull] with ω hD hO
    exact ⟨hD, hO⟩
  obtain ⟨E, hEMeas, hEFull, hShift, hInto⟩ :=
    GeodesicGeometry.Canonical.exists_invariant_full_subset μ (Edense ∩ Eorder)
      hIntersectionAE
  refine ⟨E, hEMeas, hEFull, fun _ hω => hOrderSubset (hInto hω).2, ?_⟩
  intro ω hω x plusBranch
  have hωP := hOrderSubset (hInto hω).2
  have hDenseAt (y : Lattice) :
      Tendsto (fun n => P.plus (ξE n) ω y (y + e₁)) atTop (𝓝 (ω y)) ∧
      Tendsto (fun n => P.plus (ξE n) ω y (y + e₂)) atTop atTop ∧
      Tendsto (fun n => P.plus (ξN n) ω y (y + e₂)) atTop (𝓝 (ω y)) ∧
      Tendsto (fun n => P.plus (ξN n) ω y (y + e₁)) atTop atTop := by
    have hOrigin := (hInto (hShift y ω hω)).1
    change shiftEnvironment y ω ∈ processDenseAxisLimits P ξE ξN at hOrigin
    have hCov (ξ : Direction) (e : Lattice) :
        P.plus ξ (shiftEnvironment y ω) 0 e = P.plus ξ ω y (y + e) := by
      have h := (P.covariance_on_event ω hωP ξ 0 e y).2
      simpa only [zero_add, add_comm e y] using h.symm
    simp only [processDenseAxisLimits, Set.mem_ofPred_eq] at hOrigin
    simp only [hCov] at hOrigin
    have hWeight : shiftEnvironment y ω 0 = ω y := by
      change ω (y + 0) = ω y
      rw [add_zero]
    rw [hWeight] at hOrigin
    exact hOrigin
  -- Cross-direction order and recovery extend the plus limits to minus as well.
  exact process_axis_limits_from_dense_order P ω hωP ξE ξN hDenseAt
    (hOrder ω (hInto hω).2) x plusBranch


end LPP.NoThreeGeodesics
