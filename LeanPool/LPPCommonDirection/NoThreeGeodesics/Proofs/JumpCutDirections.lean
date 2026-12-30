/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.JumpCutMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveryRecursion
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionForwardVersion
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!
# Enumeration of jump directions by rational cuts

Rational cuts of future-measurable edge increments enumerate all jump directions on a common
event of probability one. The construction supplies the countable family used in Lemma 7.3 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem jumpCutDirection_eq_closedDirection_of_sides
    (D : Set Direction) (hDdense : Dense D) (y : Lattice) (east : Bool)
    (q : ℚ) (ξ : Direction) (ω : WeightEnvironment)
    (hLower : ∀ ζ ∈ D, directionCoordinate ζ < directionCoordinate ξ →
      if east then (q : ℝ) < forwardIncrement ζ y (y + e₁) ω
      else forwardIncrement ζ y (y + e₂) ω < (q : ℝ))
    (hUpper : ∀ ζ ∈ D, directionCoordinate ξ < directionCoordinate ζ →
      ¬ (if east then (q : ℝ) < forwardIncrement ζ y (y + e₁) ω
        else forwardIncrement ζ y (y + e₂) ω < (q : ℝ))) :
    jumpCutDirection D y east q ω = closedDirection ξ := by
  classical
  let S : Set ℝ :=
    {t | ∃ ζ ∈ D, t = directionCoordinate ζ ∧
      if east then (q : ℝ) < forwardIncrement ζ y (y + e₁) ω
      else forwardIncrement ζ y (y + e₂) ω < (q : ℝ)}
  let A : Set ℝ := insert 0 S
  have hξpos : 0 < directionCoordinate ξ := by
    change (0 : ℝ) < (ξ.val.1 : ℝ)
    exact_mod_cast ξ.property.1
  have hξlt1 : directionCoordinate ξ < 1 := by
    change (ξ.val.1 : ℝ) < 1
    have hNorth : 0 < (ξ.val.2 : ℝ) := by exact_mod_cast ξ.property.2.1
    have hSum := ξ.property.2.2
    linarith
  -- The forward sign conditions bound every coordinate satisfying the cut condition by ξ.
  have hUpperSet : ∀ t ∈ S, t ≤ directionCoordinate ξ := by
    intro t ht
    rcases ht with ⟨ζ, hζD, rfl, hAccept⟩
    by_cases hζξ : directionCoordinate ξ < directionCoordinate ζ
    · exact False.elim (hUpper ζ hζD hζξ hAccept)
    · exact le_of_not_gt hζξ
  have hBounded : BddAbove A := by
    refine ⟨directionCoordinate ξ, ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with hZero | hS
    · rw [hZero]
      exact hξpos.le
    · exact hUpperSet t hS
  have hZeroMem : (0 : ℝ) ∈ A := by simp [A]
  have hNonempty : A.Nonempty := ⟨0, hZeroMem⟩
  -- Density gives directions satisfying the cut condition arbitrarily close to ξ from below.
  have hSupLower : directionCoordinate ξ ≤ sSup A := by
    by_contra hNot
    have hSupLt : sSup A < directionCoordinate ξ := lt_of_not_ge hNot
    obtain ⟨t, hSupT, htξ⟩ := exists_between hSupLt
    have htpos : 0 < t := lt_of_le_of_lt (le_csSup hBounded hZeroMem) hSupT
    let r : ℝ := (t + directionCoordinate ξ) / 2
    have htr : t < r := by dsimp [r]; linarith
    have hrξ : r < directionCoordinate ξ := by dsimp [r]; linarith
    have hrpos : 0 < r := htpos.trans htr
    have hrlt1 : r < 1 := hrξ.trans hξlt1
    let u : Set.Icc (0 : ℝ) 1 := ⟨r, hrpos.le, hrlt1.le⟩
    let closed : ClosedDirection := closedDirectionOfUnitCoordinate u
    let θ : Direction := ⟨closed.val, by
      constructor
      · change (0 : ℝ) < (closed.val.1 : ℝ)
        dsimp [closed, closedDirectionOfUnitCoordinate]
        exact hrpos
      · constructor
        · change (0 : ℝ) < (closed.val.2 : ℝ)
          dsimp [closed, closedDirectionOfUnitCoordinate]
          exact sub_pos.mpr hrlt1
        · dsimp [closed, closedDirectionOfUnitCoordinate]
          change r + (1 - r) = 1
          ring⟩
    have hθcoord : directionCoordinate θ = r := by
      change ((⟨r, hrpos.le⟩ : ℝ≥0) : ℝ) = r
      rfl
    let U : Set Direction :=
      {ζ | t < directionCoordinate ζ ∧ directionCoordinate ζ < directionCoordinate ξ}
    have hCoordContinuous : Continuous directionCoordinate := by
      fun_prop [directionCoordinate]
    have hUOpen : IsOpen U := by
      exact (isOpen_Ioi.preimage hCoordContinuous).inter
        (isOpen_Iio.preimage hCoordContinuous)
    have hUNonempty : U.Nonempty := ⟨θ, by simp [U, hθcoord, htr, hrξ]⟩
    obtain ⟨ζ, hζD, hζU⟩ := hDdense.exists_mem_open hUOpen hUNonempty
    have hζCoord : t < directionCoordinate ζ ∧
        directionCoordinate ζ < directionCoordinate ξ := hζU
    have hAccept := hLower ζ hζD hζCoord.2
    have hζMem : directionCoordinate ζ ∈ S := ⟨ζ, hζD, rfl, hAccept⟩
    have hζSup : directionCoordinate ζ ≤ sSup A :=
      le_csSup hBounded (Set.mem_insert_iff.mpr (Or.inr hζMem))
    linarith
  have hSupUpper : sSup A ≤ directionCoordinate ξ :=
    csSup_le hNonempty (by
      intro t ht
      rcases Set.mem_insert_iff.mp ht with hZero | hS
      · rw [hZero]
        exact hξpos.le
      · exact hUpperSet t hS)
  have hSup : sSup A = directionCoordinate ξ := le_antisymm hSupUpper hSupLower
  -- This coordinate is already in the unit interval, so clamping leaves it unchanged.
  apply Subtype.ext
  apply Prod.ext
  · apply NNReal.coe_injective
    change max 0 (min 1 (sSup A)) = directionCoordinate ξ
    rw [hSup]
    simp [hξpos.le, hξlt1.le]
  · apply NNReal.coe_injective
    change 1 - max 0 (min 1 (sSup A)) = (ξ.val.2 : ℝ)
    rw [hSup]
    have hSecond : 1 - directionCoordinate ξ = (ξ.val.2 : ℝ) := by
      change 1 - (ξ.val.1 : ℝ) = (ξ.val.2 : ℝ)
      linarith [ξ.property.2.2]
    simpa [hξpos.le, hξlt1.le] using hSecond

private theorem exists_jump_cut_full_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ signEqualityEvent P D ∧
      (∀ ω ∈ E, ω ∈ P.event) ∧
      (∀ ω ∈ E, ∀ ξ : Direction,
        cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω) ∧
        ∀ ζ : Direction,
          directionCoordinate ξ < directionCoordinate ζ →
            cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω)) ∧
      (∀ ω ∈ E, ∀ ζ ∈ D, ∀ a b : Lattice,
        forwardIncrement ζ a b ω = B⁻[P, ζ] ω a b ∧
        forwardIncrement ζ a b ω = B⁺[P, ζ] ω a b) := by
  classical
  have hMoment : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨EOrder, hOrderMeas, hOrderFull, _hOrderInv, hOrderP,
      hOrder, _hFaceConstant, _hFaceSign⟩ :=
    exists_process_order_event μ hμ hMoment g hShape P
  -- The order event and the shared forward-agreement event provide the needed fields.
  let EForward : Set WeightEnvironment := forwardAgreementEventOn P D
  have hForwardMeas : MeasurableSet EForward :=
    forwardAgreementEventOn_measurable P D hDcount
  have hForwardFull : weightLaw μ EForward = 1 :=
    forwardAgreementEventOn_full μ hμ hneg hpos g hShape P D hDcount
  let E : Set WeightEnvironment := EOrder ∩ EForward
  have hEMeas : MeasurableSet E := hOrderMeas.inter hForwardMeas
  have hOrderAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ EOrder :=
    (mem_ae_iff_prob_eq_one hOrderMeas).2 hOrderFull
  have hForwardAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ EForward :=
    (mem_ae_iff_prob_eq_one hForwardMeas).2 hForwardFull
  have hEAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ E := by
    filter_upwards [hOrderAE, hForwardAE] with ω hO hF
    exact ⟨hO, hF⟩
  have hEFull : weightLaw μ E = 1 :=
    (mem_ae_iff_prob_eq_one hEMeas).mp hEAE
  have hForwardAgreementAt (ω : WeightEnvironment) (hω : ω ∈ EForward) :
      ∀ ζ ∈ D, ∀ a b : Lattice,
        forwardIncrement ζ a b ω = B⁻[P, ζ] ω a b ∧
        forwardIncrement ζ a b ω = B⁺[P, ζ] ω a b :=
    (mem_forwardAgreementEventOn_iff P D ω).mp hω
  have hESign : E ⊆ signEqualityEvent P D := by
    intro ω hω
    change ω ∈ P.event ∧ ∀ ζ ∈ D, B⁻[P, ζ] ω = B⁺[P, ζ] ω
    refine ⟨hOrderP hω.1, ?_⟩
    intro ζ hζ
    funext a b
    have hAgreement := hForwardAgreementAt ω hω.2 ζ hζ a b
    exact hAgreement.1.symm.trans hAgreement.2
  refine ⟨E, hEMeas, hEFull, hESign, ?_, ?_, ?_⟩
  · intro ω hω
    exact hOrderP hω.1
  · intro ω hω ξ
    exact hOrder ω hω.1 ξ
  · intro ω hω ζ hζD a b
    exact hForwardAgreementAt ω hω.2 ζ hζD a b

/--
The future-measurable rational cuts enumerate every jump direction above each cutoff on one
common full event (Lemma 7.3).
-/
theorem Proof.jump_cut_directions_spec
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    (∀ (y : Lattice) (east : Bool) (q : ℚ),
      @Measurable WeightEnvironment ClosedDirection
        (futureSigma (antidiagonalLevel y)) inferInstance
        (jumpCutDirection D y east q)) ∧
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ signEqualityEvent P D ∧
      ∀ ω ∈ E, ∀ m : ℤ,
        ∀ ξ ∈ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω),
          ∃ (y : Lattice) (east : Bool) (q : ℚ),
            m ≤ antidiagonalLevel y ∧
            jumpCutDirection D y east q ω = closedDirection ξ := by
  classical
  obtain ⟨E, hEMeas, hEFull, hESub, hEP, hOrder, hForward⟩ :=
    exists_jump_cut_full_event μ hμ hneg hpos g hShape P D hDcount
  refine ⟨jumpCutDirection_isFutureMeasurable D hDcount, E, hEMeas,
    hEFull, hESub, ?_⟩
  · intro ω hω m ξ hξ
    have hωP : ω ∈ P.event := hEP ω hω
    -- Lemma 7.1(b) transfers agreement above m to agreement everywhere.
    have hCocycles := P.cocycles_on_event ω hωP ξ
    let Bminus : RecoveringCocycle ω :=
      ⟨B⁻[P, ξ] ω, hCocycles.1, hCocycles.2.1⟩
    let Bplus : RecoveringCocycle ω :=
      ⟨B⁺[P, ξ] ω, hCocycles.2.2.1, hCocycles.2.2.2⟩
    have hFieldNe : Bminus.val ≠ Bplus.val := by
      change B⁻[P, ξ] ω ≠ B⁺[P, ξ] ω
      exact hξ
    have hFutureEdge : ∃ y : Lattice, ∃ east : Bool,
        m ≤ antidiagonalLevel y ∧
          Bminus.val y (y + stepVector east) ≠
            Bplus.val y (y + stepVector east) := by
      by_contra hNoEdge
      have hAgreement : ∀ y : Lattice, m ≤ antidiagonalLevel y →
          ∀ east : Bool,
            Bminus.val y (y + stepVector east) =
              Bplus.val y (y + stepVector east) := by
        intro y hy east
        by_contra hNe
        exact hNoEdge ⟨y, east, hy, hNe⟩
      have hEqual := (Proof.recovering_cocycle_recursion ω Bminus).2
        Bplus m hAgreement
      exact hFieldNe (congrArg Subtype.val hEqual)
    obtain ⟨y, east, hy, hEdge⟩ := hFutureEdge
    have hForwardAt (ζ : Direction) (hζD : ζ ∈ D) (a b : Lattice) :
        forwardIncrement ζ a b ω = B⁻[P, ζ] ω a b ∧
        forwardIncrement ζ a b ω = B⁺[P, ζ] ω a b := by
      exact hForward ω hω ζ hζD a b
    have hOrderAt :
        cocycleSoutheastLE (P.minus ξ ω) (P.plus ξ ω) ∧
        ∀ ζ : Direction,
          directionCoordinate ξ < directionCoordinate ζ →
            cocycleSoutheastLE (P.plus ξ ω) (P.minus ζ ω) :=
      hOrder ω hω ξ
    cases east with
    | true =>
        -- An east-edge jump gives a strict gap and a cut whose lower set approaches ξ.
        have hEdge' : P.minus ξ ω y (y + e₁) ≠ P.plus ξ ω y (y + e₁) := by
          simpa [Bminus, Bplus, stepVector, latticeEast] using hEdge
        have hEastOrder := hOrderAt.1 y
        have hPlusLeMinus : P.plus ξ ω y (y + e₁) ≤ P.minus ξ ω y (y + e₁) := by
          simpa [cocycleSoutheastLE, latticeEast, latticeNorth] using hEastOrder.1
        have hStrict : P.plus ξ ω y (y + e₁) < P.minus ξ ω y (y + e₁) :=
          lt_of_le_of_ne hPlusLeMinus (Ne.symm hEdge')
        obtain ⟨q, hqLow, hqHigh⟩ := exists_rat_btwn hStrict
        have hLower : ∀ ζ ∈ D, directionCoordinate ζ < directionCoordinate ξ →
            (q : ℝ) < forwardIncrement ζ y (y + e₁) ω := by
          intro ζ hζD hζξ
          have hCross := (hOrder ω hω ζ).2 ξ hζξ
          have hCrossEdge := hCross y
          have hLe : P.minus ξ ω y (y + e₁) ≤ P.plus ζ ω y (y + e₁) := by
            simpa [cocycleSoutheastLE, latticeEast, latticeNorth] using hCrossEdge.1
          have hForward := hForwardAt ζ hζD y (y + e₁)
          calc
            (q : ℝ) < P.minus ξ ω y (y + e₁) := hqHigh
            _ ≤ P.plus ζ ω y (y + e₁) := hLe
            _ = forwardIncrement ζ y (y + e₁) ω := hForward.2.symm
        have hUpper : ∀ ζ ∈ D, directionCoordinate ξ < directionCoordinate ζ →
            ¬ ((q : ℝ) < forwardIncrement ζ y (y + e₁) ω) := by
          intro ζ hζD hξζ hAccept
          have hCross := (hOrder ω hω ξ).2 ζ hξζ
          have hCrossEdge := hCross y
          have hLe : P.minus ζ ω y (y + e₁) ≤ P.plus ξ ω y (y + e₁) := by
            simpa [cocycleSoutheastLE, latticeEast, latticeNorth] using hCrossEdge.1
          have hForward := hForwardAt ζ hζD y (y + e₁)
          have hForwardLt : forwardIncrement ζ y (y + e₁) ω < (q : ℝ) := by
            calc
              forwardIncrement ζ y (y + e₁) ω = P.minus ζ ω y (y + e₁) := hForward.1
              _ ≤ P.plus ξ ω y (y + e₁) := hLe
              _ < (q : ℝ) := hqLow
          exact (not_lt_of_gt hForwardLt) hAccept
        exact ⟨y, true, q, hy,
          jumpCutDirection_eq_closedDirection_of_sides D hDdense y true q ξ ω
            hLower hUpper⟩
    | false =>
        -- A north-edge jump reverses the increment inequalities but gives the same cut.
        have hEdge' : P.minus ξ ω y (y + e₂) ≠ P.plus ξ ω y (y + e₂) := by
          simpa [Bminus, Bplus, stepVector, latticeNorth] using hEdge
        have hNorthOrder := hOrderAt.1 y
        have hMinusLePlus : P.minus ξ ω y (y + e₂) ≤ P.plus ξ ω y (y + e₂) := by
          simpa [cocycleSoutheastLE, latticeEast, latticeNorth] using hNorthOrder.2
        have hStrict : P.minus ξ ω y (y + e₂) < P.plus ξ ω y (y + e₂) :=
          lt_of_le_of_ne hMinusLePlus hEdge'
        obtain ⟨q, hqLow, hqHigh⟩ := exists_rat_btwn hStrict
        have hLower : ∀ ζ ∈ D, directionCoordinate ζ < directionCoordinate ξ →
            forwardIncrement ζ y (y + e₂) ω < (q : ℝ) := by
          intro ζ hζD hζξ
          have hCross := (hOrder ω hω ζ).2 ξ hζξ
          have hCrossEdge := hCross y
          have hLe : P.plus ζ ω y (y + e₂) ≤ P.minus ξ ω y (y + e₂) := by
            simpa [cocycleSoutheastLE, latticeEast, latticeNorth] using hCrossEdge.2
          have hForward := hForwardAt ζ hζD y (y + e₂)
          calc
            forwardIncrement ζ y (y + e₂) ω = P.plus ζ ω y (y + e₂) := hForward.2
            _ ≤ P.minus ξ ω y (y + e₂) := hLe
            _ < (q : ℝ) := hqLow
        have hUpper : ∀ ζ ∈ D, directionCoordinate ξ < directionCoordinate ζ →
            ¬ (forwardIncrement ζ y (y + e₂) ω < (q : ℝ)) := by
          intro ζ hζD hξζ hAccept
          have hCross := (hOrder ω hω ξ).2 ζ hξζ
          have hCrossEdge := hCross y
          have hLe : P.plus ξ ω y (y + e₂) ≤ P.minus ζ ω y (y + e₂) := by
            simpa [cocycleSoutheastLE, latticeEast, latticeNorth] using hCrossEdge.2
          have hForward := hForwardAt ζ hζD y (y + e₂)
          have hqForward : (q : ℝ) < forwardIncrement ζ y (y + e₂) ω := by
            calc
              (q : ℝ) < P.plus ξ ω y (y + e₂) := hqHigh
              _ ≤ P.minus ζ ω y (y + e₂) := hLe
              _ = forwardIncrement ζ y (y + e₂) ω := hForward.1.symm
          exact (not_lt_of_gt hqForward) hAccept
        exact ⟨y, false, q, hy,
          jumpCutDirection_eq_closedDirection_of_sides D hDdense y false q ξ ω
            hLower hUpper⟩

end LPP.NoThreeGeodesics
