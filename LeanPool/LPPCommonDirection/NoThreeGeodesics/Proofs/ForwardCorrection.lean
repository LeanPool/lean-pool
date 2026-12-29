/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.IsDirectedInto
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionFaceInterval
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.SelectedGeodesic
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
public import LeanPool.LPPCommonDirection.Busemann.Probability.AtomlessFutureLevelNoTies
import Mathlib.Tactic
import Mathlib.Topology.Order.OrderClosed
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ForwardCorrectionEnvelopes
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CountableEnvelopeMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceEndpointMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionForwardVersion
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveryRecursionLocal
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleDiagonal
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessDirectionalLimits

/-!
# Forward corrections for Busemann branches

Countable directional envelopes define corrections measurable from future weights at a random
direction. Recovery reconstructs both Busemann branches from these corrections on a common event
of full probability. This supports Lemma 7.2 of *Geodesics with a common direction in the planar
corner growth model*.

The corrections are defined in `eq:Dpm`.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem branchDiagonalCorrection_eq_positiveParts
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment)
    (hω : ω ∈ P.event) (x : Lattice) (ξ : Direction) (plus : Bool) :
    branchDiagonalCorrection P x ξ plus ω =
      max (busemannBranch P ξ plus ω (x + e₁ + e₁) (x + e₁ + e₂)) 0 -
        max (-busemannBranch P ξ plus ω (x + e₁ + e₂) (x + e₂ + e₂)) 0 := by
  have hCocycles := P.cocycles_on_event ω hω ξ
  let B : RecoveringCocycle ω :=
    ⟨busemannBranch P ξ plus ω, by
      cases plus
      · exact ⟨hCocycles.1, hCocycles.2.1⟩
      · exact ⟨hCocycles.2.2.1, hCocycles.2.2.2⟩⟩
  have hRec := recovering_cocycle_diagonal_recursion ω B x
  cases plus <;> dsimp [B, branchDiagonalCorrection, busemannBranch] at hRec ⊢ <;>
    linarith only [hRec]

private theorem branchDiagonalCorrection_mono_of_southeastLE
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment)
    (hω : ω ∈ P.event) (x : Lattice) (ξ ζ : Direction) (plus : Bool)
    (hOrder : cocycleSoutheastLE
      (busemannBranch P ξ plus ω) (busemannBranch P ζ plus ω)) :
    branchDiagonalCorrection P x ξ plus ω ≤
      branchDiagonalCorrection P x ζ plus ω := by
  have hCocyclesξ := P.cocycles_on_event ω hω ξ
  have hCocyclesζ := P.cocycles_on_event ω hω ζ
  have haddξ : isAdditive (busemannBranch P ξ plus ω) := by
    cases plus with
    | false => simpa [busemannBranch] using hCocyclesξ.1
    | true => simpa [busemannBranch] using hCocyclesξ.2.2.1
  have haddζ : isAdditive (busemannBranch P ζ plus ω) := by
    cases plus with
    | false => simpa [busemannBranch] using hCocyclesζ.1
    | true => simpa [busemannBranch] using hCocyclesζ.2.2.1
  have hDiagonal := diagonalIncrement_mono_of_cocycleSoutheastLE
    (busemannBranch P ξ plus ω) (busemannBranch P ζ plus ω)
    haddξ haddζ hOrder x
  change diagonalIncrement (busemannBranch P ξ plus ω) x -
      (ω (x + e₁) - ω (x + e₂)) ≤
    diagonalIncrement (busemannBranch P ζ plus ω) x -
      (ω (x + e₁) - ω (x + e₂))
  exact sub_le_sub_right hDiagonal _

private theorem branchDiagonalCorrection_plus_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment)
    (hω : ω ∈ P.event) (x : Lattice) (ξ ζ : Direction)
    (hcross : cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω))
    (hwithin : cocycleSoutheastLE (P.minus ζ ω) (P.plus ζ ω)) :
    branchDiagonalCorrection P x ξ true ω ≤
      branchDiagonalCorrection P x ζ true ω := by
  have hOrder := cocycleSoutheastLE_trans hcross hwithin
  exact branchDiagonalCorrection_mono_of_southeastLE
    P ω hω x ξ ζ true hOrder

private theorem branchDiagonalCorrection_minus_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment)
    (hω : ω ∈ P.event) (x : Lattice) (ξ ζ : Direction)
    (hwithinξ : cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω))
    (hcross : cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω)) :
    branchDiagonalCorrection P x ξ false ω ≤
      branchDiagonalCorrection P x ζ false ω := by
  have hOrder := cocycleSoutheastLE_trans hwithinξ hcross
  exact branchDiagonalCorrection_mono_of_southeastLE
    P ω hω x ξ ζ false hOrder


private theorem measurable_forwardCorrection_from_face_coordinates
    (g : DifferentiableShape) (D : Set Direction) (hDcount : D.Countable)
    (hFaceLeftMeas : Measurable (faceLeftCoordinate g))
    (hFaceRightMeas : Measurable (faceRightCoordinate g)) :
      ∀ (x : Lattice) (plus : Bool) (Θ : WeightEnvironment → ClosedDirection),
        @Measurable WeightEnvironment ClosedDirection
          (futureSigma (antidiagonalLevel x + 2)) inferInstance Θ →
        @Measurable WeightEnvironment ℝ
          (futureSigma (antidiagonalLevel x + 2)) inferInstance
          (fun ω => forwardCorrection D g x (Θ ω) plus ω) := by
  classical
  -- A measurable coordinate chart extends the random closed direction across the axes.
  have hClosedCoord : Continuous (fun θ : ClosedDirection => (↑(θ.val.1) : ℝ)) := by
    fun_prop
  -- The same countable forward-agreement event serves both correction constructions.
  intro x plus Θ hΘ
  have hSecondCoord : Continuous (fun θ : ClosedDirection => (↑(θ.val.2) : ℝ)) := by
    fun_prop
  have hθcoordRaw : @Measurable WeightEnvironment ℝ
      (futureSigma (antidiagonalLevel x + 2)) inferInstance
      (fun ω : WeightEnvironment => (↑(Θ ω).val.1 : ℝ)) :=
    hClosedCoord.measurable.comp hΘ
  have hSecondRaw : @Measurable WeightEnvironment ℝ
      (futureSigma (antidiagonalLevel x + 2)) inferInstance
      (fun ω : WeightEnvironment => (↑(Θ ω).val.2 : ℝ)) :=
    hSecondCoord.measurable.comp hΘ
  let : MeasurableSpace WeightEnvironment :=
    futureSigma (antidiagonalLevel x + 2)
  have hθcoord : Measurable (fun ω : WeightEnvironment => (↑(Θ ω).val.1 : ℝ)) :=
    hθcoordRaw
  have hSecond : Measurable (fun ω : WeightEnvironment => (↑(Θ ω).val.2 : ℝ)) :=
    hSecondRaw
  let tval : WeightEnvironment → ℝ := fun ω =>
    if h : 0 < (Θ ω).val.1 ∧ (Θ ω).val.1 < 1 then (↑(Θ ω).val.1 : ℝ) else 1 / 2
  have htval : Measurable tval := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_const hθcoord |>.inter
        (measurableSet_lt hθcoord measurable_const)
    · exact hθcoord
    · exact measurable_const
  let tcoord : WeightEnvironment → Set.Ioo (0 : ℝ) 1 := fun ω => ⟨tval ω, by
      by_cases h : 0 < (Θ ω).val.1 ∧ (Θ ω).val.1 < 1
      · simp [tval, h]
      · norm_num [tval, h]⟩
  have htcoord : Measurable tcoord := htval.subtype_mk
  let ξω : WeightEnvironment → Direction :=
    fun ω => directionCoordinateHomeomorph.symm (tcoord ω)
  have hξω : Measurable ξω :=
    directionCoordinateHomeomorph.symm.continuous.measurable.comp htcoord
  have hThresholdRight : Measurable (fun ω => faceRightCoordinate g (ξω ω)) :=
    hFaceRightMeas.comp hξω
  have hThresholdLeft : Measurable (fun ω => faceLeftCoordinate g (ξω ω)) :=
    hFaceLeftMeas.comp hξω
  have hValue (ζ : Direction) (_hζ : ζ ∈ D) : Measurable (denseCorrection x ζ) := by
    have hOne : Measurable (forwardIncrement ζ (x + e₁ + e₁) (x + e₁ + e₂)) := by
      exact measurable_forwardIncrement_future ζ (antidiagonalLevel x + 2)
        (x + e₁ + e₁) (x + e₁ + e₂) (by simp [antidiagonalLevel]; omega)
        (by simp [antidiagonalLevel]; omega)
    have hTwo : Measurable (forwardIncrement ζ (x + e₁ + e₂) (x + e₂ + e₂)) := by
      exact measurable_forwardIncrement_future ζ (antidiagonalLevel x + 2)
        (x + e₁ + e₂) (x + e₂ + e₂) (by simp [antidiagonalLevel]; omega)
        (by simp [antidiagonalLevel]; omega)
    exact (hOne.max measurable_const).sub ((hTwo.neg).max measurable_const)
  have hInf := measurable_boundedInfOrZero_on_countable_set hDcount
    directionCoordinate (fun ω => faceRightCoordinate g (ξω ω))
    (fun ζ ω => denseCorrection x ζ ω)
    hThresholdRight hValue
  have hSup := measurable_boundedSupOrZero_on_countable_set hDcount
    directionCoordinate (fun ω => faceLeftCoordinate g (ξω ω))
    (fun ζ ω => denseCorrection x ζ ω)
    hThresholdLeft hValue
  let hInterior : WeightEnvironment → Prop := fun ω =>
    0 < (Θ ω).val.1 ∧ 0 < (Θ ω).val.2
  have hInteriorMeas : MeasurableSet {ω | hInterior ω} := by
    have hFirst : Measurable (fun ω : WeightEnvironment => (↑(Θ ω).val.1 : ℝ)) := hθcoord
    exact (measurableSet_lt measurable_const hFirst).inter
      (measurableSet_lt measurable_const hSecond)
  let hEnv : WeightEnvironment → ℝ := fun ω => if plus then
    boundedInfOrZero {r | ∃ ζ ∈ D,
      faceRightCoordinate g (ξω ω) < directionCoordinate ζ ∧
        r = denseCorrection x ζ ω}
    else boundedSupOrZero {r | ∃ ζ ∈ D,
      directionCoordinate ζ < faceLeftCoordinate g (ξω ω) ∧
        r = denseCorrection x ζ ω}
  have hEnvMeas : Measurable hEnv := by
    cases plus
    · simpa [hEnv] using hSup
    · simpa [hEnv] using hInf
  have hPieceMeas : Measurable (fun ω => if hInterior ω then hEnv ω else 0) :=
    Measurable.ite hInteriorMeas hEnvMeas measurable_const
  have hEq :
      (fun ω => forwardCorrection D g x (Θ ω) plus ω) =
        (fun ω => if hInterior ω then hEnv ω else 0) := by
    funext ω
    by_cases hInt : hInterior ω
    · have hCoord : 0 < (Θ ω).val.1 ∧ (Θ ω).val.1 < 1 := by
        constructor
        · exact_mod_cast hInt.1
        · have hsum := (Θ ω).property
          have hsecond : 0 < ((Θ ω).val.2 : ℝ) := by exact_mod_cast hInt.2
          change ((Θ ω).val.1 : ℝ) + ((Θ ω).val.2 : ℝ) = 1 at hsum
          linarith
      have hTval : tval ω = (Θ ω).val.1 := by simp [tval, hCoord]
      have hDir : closedDirection (ξω ω) = Θ ω := by
        apply Subtype.ext
        apply Prod.ext
        · change Real.toNNReal (tval ω) = (Θ ω).val.1
          rw [hTval]
          exact Real.toNNReal_coe
        · have hsum := (Θ ω).property
          have hsecond : 1 - tval ω = (Θ ω).val.2 := by
            rw [hTval]
            change ((Θ ω).val.1 : ℝ) + ((Θ ω).val.2 : ℝ) = 1 at hsum
            linarith
          change Real.toNNReal (1 - tval ω) = (Θ ω).val.2
          rw [hsecond]
          exact Real.toNNReal_coe
      have hUnderlying : (Θ ω).val = (ξω ω).val := by
        simpa [closedDirection] using
          congrArg (fun θ : ClosedDirection => θ.val) hDir.symm
      have hReconstruct :
          (⟨(Θ ω).val, ⟨hInt.1, hInt.2, (Θ ω).property⟩⟩ : Direction) = ξω ω := by
        apply Subtype.ext
        exact hUnderlying
      simp [forwardCorrection, hInt, ξω, hReconstruct, hEnv, hInterior]
    · have hAxis : ¬(0 < (Θ ω).val.1 ∧ 0 < (Θ ω).val.2) := hInt
      simp [forwardCorrection, hAxis, hInterior]
  rw [hEq]
  exact hPieceMeas

/-- `eq:Dpm`: defaulted forward corrections are measurable for a random direction measurable
from future weights, and both one-sided branches are reconstructed on one full sign-equality
event. -/
theorem Proof.forward_correction_spec
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    (∀ (x : Lattice) (plus : Bool) (Θ : WeightEnvironment → ClosedDirection),
      @Measurable WeightEnvironment ClosedDirection
        (futureSigma (antidiagonalLevel x + 2)) inferInstance Θ →
      @Measurable WeightEnvironment ℝ
        (futureSigma (antidiagonalLevel x + 2)) inferInstance
        (fun ω => forwardCorrection D g x (Θ ω) plus ω)) ∧
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ signEqualityEvent P D ∧
      ∀ ω ∈ E, ∀ (ξ : Direction) (plus : Bool) (x : Lattice),
        branchField P ξ plus ω (x + e₁) (x + e₂) =
          ω (x + e₁) - ω (x + e₂) +
            forwardCorrection D g x (closedDirection ξ) plus ω := by
  classical
  obtain ⟨_hFaceMono, hFaceLeftMeas, hFaceRightMeas⟩ :=
    face_endpoint_coordinates_monotone_and_measurable μ hμ hneg hpos g hShape
  have hMoment : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨Eorder, hOrderMeas, hOrderFull, _, hOrderSub, hOrder, _hFaceConst, _⟩ :=
    exists_process_order_event μ hμ hMoment g hShape P
  obtain ⟨Elimit, left, right, hLimitMeas, hLimitFull, _hLimitSub, hLimitFace,
      hSidedLimits⟩ := exists_process_directional_limits μ hμ hneg hpos g hShape P
  let Eforward : Set WeightEnvironment := forwardAgreementEventOn P D
  have hForwardMeas : MeasurableSet Eforward :=
    forwardAgreementEventOn_measurable P D hDcount
  have hForwardFull : weightLaw μ Eforward = 1 :=
    forwardAgreementEventOn_full μ hμ hneg hpos g hShape P D hDcount
  let E : Set WeightEnvironment := Eorder ∩ (Elimit ∩ Eforward)
  have hEMeas : MeasurableSet E := hOrderMeas.inter (hLimitMeas.inter hForwardMeas)
  have hEAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ E := by
    have hOrderAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Eorder :=
      (mem_ae_iff_prob_eq_one hOrderMeas).2 hOrderFull
    have hLimitAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Elimit :=
      (mem_ae_iff_prob_eq_one hLimitMeas).2 hLimitFull
    have hForwardAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ Eforward :=
      (mem_ae_iff_prob_eq_one hForwardMeas).2 hForwardFull
    filter_upwards [hOrderAE, hLimitAE, hForwardAE] with ω ho hl hf
    exact ⟨ho, ⟨hl, hf⟩⟩
  have hEFull : weightLaw μ E = 1 := (mem_ae_iff_prob_eq_one hEMeas).mp hEAE
  have hForwardAgreementAt (ω : WeightEnvironment) (hω : ω ∈ Eforward) :
      ∀ ζ ∈ D, ∀ a b : Lattice,
        forwardIncrement ζ a b ω = B⁻[P, ζ] ω a b ∧
        forwardIncrement ζ a b ω = B⁺[P, ζ] ω a b :=
    (mem_forwardAgreementEventOn_iff P D ω).mp hω
  have hESign : E ⊆ signEqualityEvent P D := by
    intro ω hω
    change ω ∈ P.event ∧ ∀ ζ ∈ D, B⁻[P, ζ] ω = B⁺[P, ζ] ω
    refine ⟨hOrderSub hω.1, ?_⟩
    intro ζ hζ
    funext a b
    have hagree := hForwardAgreementAt ω hω.2.2 ζ hζ a b
    exact hagree.1.symm.trans hagree.2
  refine ⟨measurable_forwardCorrection_from_face_coordinates g D hDcount
    hFaceLeftMeas hFaceRightMeas, ?_⟩
  refine ⟨E, hEMeas, hEFull, hESign, ?_⟩
  intro ω hω ξ plus x
  have hPEvent : ω ∈ P.event := hOrderSub hω.1
  have hForwardAtω := hForwardAgreementAt ω hω.2.2
  have hOrderω := hOrder ω hω.1
  -- The process order makes each branch's diagonal correction increase with direction.
  have hPlusMono (ζ η : Direction) (hζη : directionCoordinate ζ < directionCoordinate η) :
      branchDiagonalCorrection P x ζ true ω ≤ branchDiagonalCorrection P x η true ω := by
    exact branchDiagonalCorrection_plus_le P ω hPEvent x ζ η
      ((hOrderω ζ).2 η hζη) ((hOrderω η).1)
  have hMinusMono (ζ η : Direction) (hζη : directionCoordinate ζ < directionCoordinate η) :
      branchDiagonalCorrection P x ζ false ω ≤ branchDiagonalCorrection P x η false ω := by
    exact branchDiagonalCorrection_minus_le P ω hPEvent x ζ η
      ((hOrderω ζ).1) ((hOrderω ζ).2 η hζη)
  -- The face interval identifies its least and greatest directions with the face endpoints.
  have hEndsOrder : directionCoordinate (left ξ) ≤ directionCoordinate (right ξ) :=
    ((hLimitFace ξ).2.1).trans ((hLimitFace ξ).2.2)
  have hRightEnd : faceRightCoordinate g ξ = directionCoordinate (right ξ) := by
    unfold faceRightCoordinate
    have hMem : directionCoordinate (right ξ) ∈ directionCoordinate '' gFace g ξ := by
      refine ⟨right ξ, ?_, rfl⟩
      rw [(hLimitFace ξ).1]
      exact ⟨hEndsOrder, le_rfl⟩
    refine IsGreatest.csSup_eq ⟨hMem, ?_⟩
    rintro t ⟨ζ, hζ, rfl⟩
    rw [(hLimitFace ξ).1] at hζ
    exact hζ.2
  have hLeftEnd : faceLeftCoordinate g ξ = directionCoordinate (left ξ) := by
    unfold faceLeftCoordinate
    have hMem : directionCoordinate (left ξ) ∈ directionCoordinate '' gFace g ξ := by
      refine ⟨left ξ, ?_, rfl⟩
      rw [(hLimitFace ξ).1]
      exact ⟨le_rfl, hEndsOrder⟩
    refine IsLeast.csInf_eq ⟨hMem, ?_⟩
    rintro t ⟨ζ, hζ, rfl⟩
    rw [(hLimitFace ξ).1] at hζ
    exact hζ.1
  -- The sided limits transfer to the diagonal correction at the two endpoints.
  have hRightEndpointEq :=
    (hSidedLimits ω hω.2.1 ξ true (x + e₁) (x + e₂)).2.1
  have hLeftEndpointEq :=
    (hSidedLimits ω hω.2.1 ξ false (x + e₁) (x + e₂)).2.2.2
  have hDenseCorrection (ζ : Direction) (hζ : ζ ∈ D) :
      denseCorrection x ζ ω = branchDiagonalCorrection P x ζ true ω ∧
      denseCorrection x ζ ω = branchDiagonalCorrection P x ζ false ω := by
    have hagree := hForwardAtω ζ hζ
    have hFirst := hagree (x + e₁ + e₁) (x + e₁ + e₂)
    have hSecond := hagree (x + e₁ + e₂) (x + e₂ + e₂)
    constructor
    · calc
        denseCorrection x ζ ω =
            max (P.plus ζ ω (x + e₁ + e₁) (x + e₁ + e₂)) 0 -
              max (-P.plus ζ ω (x + e₁ + e₂) (x + e₂ + e₂)) 0 := by
                simp [denseCorrection, hFirst.2, hSecond.2]
        _ = branchDiagonalCorrection P x ζ true ω :=
          (branchDiagonalCorrection_eq_positiveParts P ω hPEvent x ζ true).symm
    · calc
        denseCorrection x ζ ω =
            max (P.minus ζ ω (x + e₁ + e₁) (x + e₁ + e₂)) 0 -
              max (-P.minus ζ ω (x + e₁ + e₂) (x + e₂ + e₂)) 0 := by
                simp [denseCorrection, hFirst.1, hSecond.1]
        _ = branchDiagonalCorrection P x ζ false ω :=
          (branchDiagonalCorrection_eq_positiveParts P ω hPEvent x ζ false).symm
  have hRightFieldLimit :=
    (hSidedLimits ω hω.2.1 ξ true (x + e₁) (x + e₂)).1
  have hLeftFieldLimit :=
    (hSidedLimits ω hω.2.1 ξ false (x + e₁) (x + e₂)).2.2.1
  have hEnvelopes := forward_correction_envelopes P D ω ξ x hDdense (left ξ) (right ξ)
    hRightEnd hLeftEnd hRightFieldLimit hRightEndpointEq hLeftFieldLimit hLeftEndpointEq
    hPlusMono hMinusMono hDenseCorrection
  have hRightEnvelope := hEnvelopes.1
  have hLeftEnvelope := hEnvelopes.2
  have hClosedInterior :
      0 < (closedDirection ξ).val.1 ∧ 0 < (closedDirection ξ).val.2 := by
    constructor
    · exact_mod_cast ξ.property.1
    · exact_mod_cast ξ.property.2.1
  have hReconstruct :
      (⟨(closedDirection ξ).val,
        ⟨hClosedInterior.1, hClosedInterior.2, (closedDirection ξ).property⟩⟩ : Direction) = ξ := by
    apply Subtype.ext
    rfl
  -- The envelope identity and recovery recursion give both branch formulas.
  cases plus with
  | false =>
      have hCorrection :
          forwardCorrection D g x (closedDirection ξ) false ω =
            branchDiagonalCorrection P x ξ false ω := by
        simpa [forwardCorrection, hClosedInterior, hReconstruct] using hLeftEnvelope
      rw [hCorrection]
      simp [branchField, busemannBranch, branchDiagonalCorrection]
  | true =>
      have hCorrection :
          forwardCorrection D g x (closedDirection ξ) true ω =
            branchDiagonalCorrection P x ξ true ω := by
        simpa [forwardCorrection, hClosedInterior, hReconstruct] using hRightEnvelope
      rw [hCorrection]
      simp [branchField, busemannBranch, branchDiagonalCorrection]


end LPP.NoThreeGeodesics
