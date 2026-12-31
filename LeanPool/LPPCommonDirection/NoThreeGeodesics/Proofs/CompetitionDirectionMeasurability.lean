/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceGeometry
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates

/-!
# Future measurability of competition directions

Finite competition cuts depend measurably on weights strictly above their root. Taking a limit,
with a fixed default when needed, gives a direction measurable from the same weights. This
supports Remark 4.4 and Lemma 7.2 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem competitionCutIndex_measurable (y : Lattice) (n : ℕ) :
    Measurable[futureSigma (antidiagonalLevel y + 1)]
      (fun ω : WeightEnvironment => competitionCutIndex ω y n) := by
  let : MeasurableSpace WeightEnvironment :=
    futureSigma (antidiagonalLevel y + 1)
  let m := antidiagonalLevel y + 1
  have hEastLevel : antidiagonalLevel (y + e₁) = m := by
    simp [m, antidiagonalLevel, latticeEast]
    ring
  have hNorthLevel : antidiagonalLevel (y + e₂) = m := by
    simp [m, antidiagonalLevel, latticeNorth]
    ring
  let pass (k : ℕ) (ω : WeightEnvironment) : Prop :=
    k = 0 ∨
      passageTo ω (y + e₁) (competitionTarget y (n + 1) k) ≤
        passageTo ω (y + e₂) (competitionTarget y (n + 1) k)
  -- Measurable finite comparisons give a measurable finite cut supremum.
  have hTerm (k : ℕ) : Measurable[futureSigma m]
      (fun ω : WeightEnvironment => if pass k ω then k else 0) := by
    have hEast : Measurable[futureSigma m]
        (fun ω : WeightEnvironment =>
          passageTo ω (y + e₁) (competitionTarget y (n + 1) k)) := by
      exact measurable_future_passageTo_of_level m (y + e₁)
        (competitionTarget y (n + 1) k) (by rw [hEastLevel])
    have hNorth : Measurable[futureSigma m]
        (fun ω : WeightEnvironment =>
          passageTo ω (y + e₂) (competitionTarget y (n + 1) k)) := by
      exact measurable_future_passageTo_of_level m (y + e₂)
        (competitionTarget y (n + 1) k) (by rw [hNorthLevel])
    have hCompare : MeasurableSet[futureSigma m]
        {ω : WeightEnvironment |
          passageTo ω (y + e₁) (competitionTarget y (n + 1) k) ≤
            passageTo ω (y + e₂) (competitionTarget y (n + 1) k)} :=
      measurableSet_le hEast hNorth
    have hPass : MeasurableSet[futureSigma m] {ω : WeightEnvironment | pass k ω} := by
      change MeasurableSet[futureSigma m]
        {ω : WeightEnvironment | k = 0 ∨
          passageTo ω (y + e₁) (competitionTarget y (n + 1) k) ≤
            passageTo ω (y + e₂) (competitionTarget y (n + 1) k)}
      rw [Set.ofPred_or]
      have hZero : MeasurableSet[futureSigma m]
          {ω : WeightEnvironment | k = 0} := by
        by_cases hk : k = 0 <;> simp [hk]
      exact hZero.union hCompare
    exact Measurable.ite hPass measurable_const measurable_const
  have hSup : Measurable[futureSigma m]
      (fun ω : WeightEnvironment =>
        (Finset.range (n + 1)).sup fun k => if pass k ω then k else 0) := by
    have hSup' : Measurable (fun ω : WeightEnvironment =>
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => if pass k ω then k else 0)) :=
      Finset.measurable_range_sup'' (fun k _ => hTerm k)
    convert hSup' using 1
    ext ω
    exact (Finset.sup'_eq_sup Finset.nonempty_range_add_one _).symm
  have hEq : (fun ω : WeightEnvironment => competitionCutIndex ω y n) =
      fun ω => (Finset.range (n + 1)).sup fun k => if pass k ω then k else 0 := by
    funext ω
    simp [competitionCutIndex, pass, Finset.sup_ite]
    rfl
  rw [hEq]
  exact hSup

private noncomputable def interiorFirstCoordinate (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then x else 1 / 2

private theorem interiorFirstCoordinate_pos (x : ℝ) :
    0 < interiorFirstCoordinate x := by
  dsimp [interiorFirstCoordinate]
  split_ifs with hx
  · exact hx.1
  · norm_num

private theorem interiorFirstCoordinate_lt_one (x : ℝ) :
    interiorFirstCoordinate x < 1 := by
  dsimp [interiorFirstCoordinate]
  split_ifs with hx
  · exact hx.2
  · norm_num

private noncomputable def directionOfFirst (x : ℝ) : Direction := by
  classical
  let t := interiorFirstCoordinate x
  have ht0 := interiorFirstCoordinate_pos x
  have ht1 := interiorFirstCoordinate_lt_one x
  exact ⟨(Real.toNNReal t, Real.toNNReal (1 - t)),
    ⟨Real.toNNReal_pos.mpr ht0,
      Real.toNNReal_pos.mpr (sub_pos.mpr ht1), by
        rw [Real.coe_toNNReal _ ht0.le,
          Real.coe_toNNReal _ (sub_nonneg.mpr ht1.le)]
        ring⟩⟩

private theorem directionOfFirst_eq
    (ξ : Direction) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hcoord : x = (ξ.val.1 : ℝ)) : directionOfFirst x = ξ := by
  apply interiorDirection_eq_of_first_coordinate
  change (Real.toNNReal (interiorFirstCoordinate x) : ℝ) = (ξ.val.1 : ℝ)
  rw [show interiorFirstCoordinate x = x by
    simp only [interiorFirstCoordinate, hx0, hx1, and_self, ite_true], Real.coe_toNNReal _ hx0.le]
  exact hcoord

private theorem measurable_directionOfFirst : Measurable directionOfFirst := by
  have hClamp : Measurable interiorFirstCoordinate := by
    unfold interiorFirstCoordinate
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)
    · exact measurable_id
    · exact measurable_const
  have hQuadrant : Measurable (fun x : ℝ =>
      (Real.toNNReal (interiorFirstCoordinate x),
        Real.toNNReal (1 - interiorFirstCoordinate x))) := by
    exact (measurable_real_toNNReal.comp hClamp).prodMk
      (measurable_real_toNNReal.comp (measurable_const.sub hClamp))
  unfold directionOfFirst
  exact hQuadrant.subtype_mk

private theorem competitionInterface_measurable (y : Lattice) (n : ℕ) :
    Measurable[futureSigma (antidiagonalLevel y + 1)]
      (fun ω : WeightEnvironment => competitionInterface ω y n) := by
  have hCut := competitionCutIndex_measurable y n
  unfold competitionInterface
  fun_prop

private theorem normalizedCompetitionInterface_measurable (y : Lattice) (n : ℕ) :
    Measurable[futureSigma (antidiagonalLevel y + 1)]
      (fun ω : WeightEnvironment => normalizedCompetitionInterface ω y n) := by
  have hInterface := competitionInterface_measurable y n
  unfold normalizedCompetitionInterface
  exact ((measurable_fst.comp hInterface).div_const _).prodMk
    ((measurable_snd.comp hInterface).div_const _)

-- Reduce vector convergence to a first-coordinate limit in the interior.
private theorem competitionDirection_interior_limit_iff
    (y : Lattice) (ω : WeightEnvironment) :
    (∃ ξ : Direction,
      Tendsto (fun n => normalizedCompetitionInterface ω y n) atTop
        (𝓝 (quadrantInclusion ξ.val))) ↔
    ∃ r : ℝ,
      Tendsto (fun n => (normalizedCompetitionInterface ω y n).1) atTop (𝓝 r) ∧
        0 < r ∧ r < 1 := by
  constructor
  · rintro ⟨ξ, hξ⟩
    let r : ℝ := ξ.val.1
    have hFirst : Tendsto (fun n => (normalizedCompetitionInterface ω y n).1)
        atTop (𝓝 r) := by
      have h := (continuous_fst.tendsto (quadrantInclusion ξ.val)).comp hξ
      change Tendsto (fun n =>
        (normalizedCompetitionInterface ω y n).1) atTop
          (𝓝 (quadrantInclusion ξ.val).1) at h
      simpa [r, quadrantInclusion] using h
    have hr0 : 0 < r := by exact_mod_cast ξ.property.1
    have hr1 : r < 1 := by
      have hsum := ξ.property.2.2
      have hsecond : (ξ.val.2 : ℝ) > 0 := by exact_mod_cast ξ.property.2.1
      dsimp [r]
      linarith
    exact ⟨r, hFirst, hr0, hr1⟩
  · rintro ⟨r, hFirst, hr0, hr1⟩
    let ξ : Direction :=
      ⟨(Real.toNNReal r, Real.toNNReal (1 - r)),
        ⟨Real.toNNReal_pos.mpr hr0,
          Real.toNNReal_pos.mpr (sub_pos.mpr hr1), by
            rw [Real.coe_toNNReal _ hr0.le,
              Real.coe_toNNReal _ (sub_nonneg.mpr hr1.le)]
            ring⟩⟩
    have hCoordinates : quadrantInclusion ξ.val = (r, 1 - r) := by
      simp [quadrantInclusion, ξ, Real.coe_toNNReal _ hr0.le,
        Real.coe_toNNReal _ (sub_nonneg.mpr hr1.le)]
    refine ⟨ξ, ?_⟩
    rw [hCoordinates]
    exact normalizedCompetitionInterface_tendsto_of_fst ω y r hFirst

/-- `eq:ci-meas`: the defaulted competition direction is measurable from levels strictly above
its root. -/
theorem Proof.competition_direction_forward_measurable (y : Lattice) :
    @Measurable WeightEnvironment Direction
      (futureSigma (antidiagonalLevel y + 1)) inferInstance
      (fun ω => competitionDirection ω y) := by
  classical
  let : MeasurableSpace WeightEnvironment := futureSigma (antidiagonalLevel y + 1)
  let first : ℕ → WeightEnvironment → ℝ :=
    fun n ω => (normalizedCompetitionInterface ω y n).1
  have hFirst (n : ℕ) : Measurable (first n) := by
    exact measurable_fst.comp (normalizedCompetitionInterface_measurable y n)
  let converges : Set WeightEnvironment :=
    {ω | ∃ r : ℝ, Tendsto (first · ω) atTop (𝓝 r)}
  -- Convergence and an interior limit define the measurable selection event.
  have hConverges : MeasurableSet converges := by
    exact StronglyMeasurable.measurableSet_exists_tendsto
      (fun n => (hFirst n).stronglyMeasurable)
  have hLimit : Measurable (fun ω => limUnder atTop (first · ω)) := by
    exact (StronglyMeasurable.limUnder
      (fun n => (hFirst n).stronglyMeasurable)).measurable
  let interior : Set WeightEnvironment :=
    {ω | 0 < limUnder atTop (first · ω) ∧ limUnder atTop (first · ω) < 1}
  have hInterior : MeasurableSet interior := by
    exact (measurableSet_lt measurable_const hLimit).inter
      (measurableSet_lt hLimit measurable_const)
  let limitEvent := converges ∩ interior
  have hLimitEvent : MeasurableSet limitEvent := hConverges.inter hInterior
  have hEventEq :
      {ω | ∃ ξ : Direction,
        Tendsto (fun n => normalizedCompetitionInterface ω y n) atTop
          (𝓝 (quadrantInclusion ξ.val))} = limitEvent := by
    ext ω
    constructor
    · intro h
      rcases (competitionDirection_interior_limit_iff y ω).mp h with
        ⟨r, hr, hr0, hr1⟩
      have hlim : limUnder atTop (first · ω) = r := by
        simpa [first] using hr.limUnder_eq
      refine ⟨⟨r, ?_⟩, ?_, ?_⟩
      · simpa [first] using hr
      · simpa [hlim] using hr0
      · simpa [hlim] using hr1
    · rintro ⟨hconv, hr0, hr1⟩
      rcases hconv with ⟨r, hr⟩
      have hToLimit : Tendsto (first · ω) atTop
          (𝓝 (limUnder atTop (first · ω))) := by
        change Tendsto (first · ω) atTop
          (𝓝 (limUnder atTop (fun n => first n ω)))
        rw [hr.limUnder_eq]
        exact hr
      exact (competitionDirection_interior_limit_iff y ω).mpr
        ⟨limUnder atTop (first · ω), by simpa using hToLimit, hr0, hr1⟩
  -- Identify the chosen limit on the convergence event and the default outside it.
  have hDirectionEq : (fun ω => competitionDirection ω y) =
      fun ω => if ω ∈ limitEvent then
        directionOfFirst (limUnder atTop (first · ω)) else defaultDirection := by
    funext ω
    by_cases hOriginal : ∃ ξ : Direction,
        Tendsto (fun n => normalizedCompetitionInterface ω y n) atTop
          (𝓝 (quadrantInclusion ξ.val))
    · let ξ : Direction := Classical.choose hOriginal
      have hξ : Tendsto (fun n => normalizedCompetitionInterface ω y n) atTop
          (𝓝 (quadrantInclusion ξ.val)) := by
        exact Classical.choose_spec hOriginal
      have hlimitEvent : ω ∈ limitEvent := by
        rw [← hEventEq]
        exact hOriginal
      have hFirstLimit : Tendsto (first · ω) atTop (𝓝 (ξ.val.1 : ℝ)) := by
        have h := (continuous_fst.tendsto (quadrantInclusion ξ.val)).comp hξ
        change Tendsto (fun n => (normalizedCompetitionInterface ω y n).1)
          atTop (𝓝 (quadrantInclusion ξ.val).1) at h
        simpa [first, quadrantInclusion] using h
      have hcoord : limUnder atTop (first · ω) = (ξ.val.1 : ℝ) := by
        change limUnder atTop (fun n => first n ω) = _
        exact hFirstLimit.limUnder_eq
      have hξ0 : 0 < (ξ.val.1 : ℝ) := by exact_mod_cast ξ.property.1
      have hξ1 : (ξ.val.1 : ℝ) < 1 := by
        have hsum := ξ.property.2.2
        have hsecond : (ξ.val.2 : ℝ) > 0 := by exact_mod_cast ξ.property.2.1
        linarith
      unfold competitionDirection
      rw [dite_eq_left hOriginal, ite_eq_left hlimitEvent]
      change ξ = directionOfFirst (limUnder atTop (first · ω))
      rw [hcoord]
      exact (directionOfFirst_eq ξ _ hξ0 hξ1 rfl).symm
    · have hnotEvent : ω ∉ limitEvent := by
        intro hω
        rw [← hEventEq] at hω
        exact hOriginal hω
      unfold competitionDirection
      rw [dite_eq_right hOriginal]
      rw [ite_eq_right hnotEvent]
  -- Select the limit on the measurable convergence set and the default elsewhere.
  have hSelected : Measurable (fun ω : WeightEnvironment =>
      if ω ∈ limitEvent then directionOfFirst (limUnder atTop (first · ω))
      else defaultDirection) := by
    have hDir : Measurable (fun ω : WeightEnvironment =>
        directionOfFirst (limUnder atTop (first · ω))) :=
      measurable_directionOfFirst.comp hLimit
    exact Measurable.ite hLimitEvent hDir measurable_const
  rw [hDirectionEq]
  exact hSelected

end LPP.NoThreeGeodesics
