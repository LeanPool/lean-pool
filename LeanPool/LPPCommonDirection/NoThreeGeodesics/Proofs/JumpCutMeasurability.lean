/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Future measurability of rational cuts

A rational cut that locates a jump direction depends measurably on weights above its level
cutoff. This is the measurability step in Lemma 7.3 of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Set LPPDifferentiability LPP.Busemann
open scoped Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private def CutAccepts (y : Lattice) (east : Bool)
    (q : ℚ) (ζ : Direction) (ω : WeightEnvironment) : Prop :=
  if east then (q : ℝ) < forwardIncrement ζ y (y + e₁) ω
  else forwardIncrement ζ y (y + e₂) ω < (q : ℝ)

private noncomputable def cutValue (y : Lattice) (east : Bool)
    (q : ℚ) (ζ : Direction) (ω : WeightEnvironment) : ℝ := by
  classical
  exact if CutAccepts y east q ζ ω then directionCoordinate ζ else 0

private noncomputable def cutIndexValue (D : Set Direction) (y : Lattice) (east : Bool)
    (q : ℚ) (i : Option {ζ : Direction // ζ ∈ D})
    (ω : WeightEnvironment) : ℝ :=
  match i with
  | none => 0
  | some ζ => cutValue y east q ζ.val ω

private def cutAcceptedCoordinates (D : Set Direction) (y : Lattice)
    (east : Bool) (q : ℚ) (ω : WeightEnvironment) : Set ℝ :=
    {t | ∃ ζ ∈ D, t = directionCoordinate ζ ∧ CutAccepts y east q ζ ω}

/--
Every prescribed rational cut is measurable from the future weights, as required in the proof of
Lemma 7.3.
-/
theorem jumpCutDirection_isFutureMeasurable
    (D : Set Direction) (hDcount : D.Countable) :
    ∀ (y : Lattice) (east : Bool) (q : ℚ),
      @Measurable WeightEnvironment ClosedDirection
        (futureSigma (antidiagonalLevel y)) inferInstance
        (jumpCutDirection D y east q) := by
  classical
  intro y east q
  let m := antidiagonalLevel y
  let : MeasurableSpace WeightEnvironment := futureSigma m
  -- Every forward quadrant based at y is contained in the level future.
  have hSigma :=
    forwardQuadrantSigma_le_futureSigma_of_cutoff y (antidiagonalLevel y) le_rfl
  have hyEast : y ≤ y + e₁ := by
    change y.1 ≤ y.1 + 1 ∧ y.2 ≤ y.2 + 0
    constructor <;> omega
  have hyNorth : y ≤ y + e₂ := by
    change y.1 ≤ y.1 + 0 ∧ y.2 ≤ y.2 + 1
    constructor <;> omega
  -- The limit result makes each edge increment measurable there.
  have hIncMeas (ζ : Direction) (north : Bool) :
      Measurable (fun ω : WeightEnvironment =>
        if north then forwardIncrement ζ y (y + e₂) ω
        else forwardIncrement ζ y (y + e₁) ω) := by
    cases north with
    | true =>
      have hForward : IsForwardMeasurable
          (fun a b ω => forwardIncrement ζ a b ω) :=
        forwardIncrement_isForwardMeasurable ζ
      have hMeas := hForward y y (y + e₂) le_rfl hyNorth
      simpa using hMeas.mono hSigma le_rfl
    | false =>
      have hForward : IsForwardMeasurable
          (fun a b ω => forwardIncrement ζ a b ω) :=
        forwardIncrement_isForwardMeasurable ζ
      have hMeas := hForward y y (y + e₁) le_rfl hyEast
      simpa using hMeas.mono hSigma le_rfl
  let S : WeightEnvironment → Set ℝ :=
    fun ω => cutAcceptedCoordinates D y east q ω
  let indices := Option {ζ : Direction // ζ ∈ D}
  let values : indices → WeightEnvironment → ℝ :=
    fun i ω => cutIndexValue D y east q i ω
  have hValues (i : indices) : Measurable (values i) := by
    cases i with
    | none => exact measurable_const
    | some ζ =>
      have hInc : Measurable (fun ω : WeightEnvironment =>
          forwardIncrement ζ.val y (y + e₁) ω) := by
        simpa using hIncMeas ζ.val false
      have hIncNorth : Measurable (fun ω : WeightEnvironment =>
          forwardIncrement ζ.val y (y + e₂) ω) := by
        simpa using hIncMeas ζ.val true
      have hAccepted : MeasurableSet {ω : WeightEnvironment |
          CutAccepts y east q ζ.val ω} := by
        cases east with
        | false =>
          exact measurableSet_lt hIncNorth measurable_const
        | true =>
          exact measurableSet_lt measurable_const hInc
      change Measurable (fun ω : WeightEnvironment =>
        if CutAccepts y east q ζ.val ω then directionCoordinate ζ.val else 0)
      exact Measurable.ite hAccepted measurable_const measurable_const
  let : Countable {ζ : Direction // ζ ∈ D} := hDcount.to_subtype
  have hSup : Measurable (fun ω : WeightEnvironment =>
      ⨆ i : indices, values i ω) := by
    exact Measurable.iSup hValues
  -- The indexed family has range equal to the cut coordinates with zero adjoined.
  have hRange (ω : WeightEnvironment) :
      Set.range (fun i : indices => values i ω) = insert 0 (S ω) := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | none => simp [values, cutIndexValue]
      | some ζ =>
        by_cases hAccept : CutAccepts y east q ζ.val ω
        · right
          change values (some ζ) ω ∈ S ω
          rw [show values (some ζ) ω = directionCoordinate ζ.val by
            simp [values, cutIndexValue, cutValue, hAccept]]
          exact ⟨ζ.val, ζ.property, rfl, hAccept⟩
        · left
          simp [values, cutIndexValue, cutValue, hAccept]
    · intro ht
      rcases Set.mem_insert_iff.mp ht with ht0 | hCoordinate
      · exact ⟨none, by simp [values, cutIndexValue, ht0]⟩
      · rcases hCoordinate with ⟨ζ, hζ, rfl, hAccept⟩
        exact ⟨some ⟨ζ, hζ⟩, by simp [values, cutIndexValue, cutValue, hAccept]⟩
  have hSupEq (ω : WeightEnvironment) :
      sSup (insert 0 (S ω)) = ⨆ i : indices, values i ω := by
    rw [← hRange ω, sSup_range]
  let raw : WeightEnvironment → ℝ := fun ω => ⨆ i : indices, values i ω
  have hRaw : Measurable raw := hSup
  -- Clamping the supremum to the unit interval is measurable.
  let clamped : WeightEnvironment → ℝ := fun ω => max 0 (min 1 (raw ω))
  have hClamp : Measurable clamped := measurable_const.max (measurable_const.min hRaw)
  let unitCoordinate : WeightEnvironment → Set.Icc (0 : ℝ) 1 := fun ω =>
    ⟨clamped ω, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hUnitCoordinate : Measurable unitCoordinate := hClamp.subtype_mk
  have hDirection : Measurable
      (fun t : Set.Icc (0 : ℝ) 1 => closedDirectionOfUnitCoordinate t) := by
    fun_prop [closedDirectionOfUnitCoordinate]
  have hCut : Measurable
      (fun ω : WeightEnvironment =>
        closedDirectionOfUnitCoordinate (unitCoordinate ω)) :=
    hDirection.comp hUnitCoordinate
  have hEq :
      (fun ω : WeightEnvironment => jumpCutDirection D y east q ω) =
        (fun ω => closedDirectionOfUnitCoordinate (unitCoordinate ω)) := by
    funext ω
    unfold jumpCutDirection unitCoordinate clamped raw
    rw [← hSupEq ω]
    simp [S, cutAcceptedCoordinates, CutAccepts]
  change Measurable (fun ω : WeightEnvironment => jumpCutDirection D y east q ω)
  rw [hEq]
  exact hCut

end LPP.NoThreeGeodesics
