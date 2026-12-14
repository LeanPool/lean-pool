/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Data.Int.Interval

/-! Endpoint events and counting integer heights for the free-plane lower tail. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)
open scoped NNReal ENNReal Topology BigOperators

theorem regLow_transverse_eq (s : ℕ) (t : ℝ) (x y : ℤ) :
    regTransverse t (vtx 0 x) (vtx s y) = (y : ℝ) - x - t * s := by
  simp [regTransverse, vtx]

theorem regLow_linear_eq (μ : PtNorm 1) (s : ℕ) (t b : ℝ) (x y : ℤ) :
    regLinear μ t b (vtx 0 x) (vtx s y) =
      slopeCost μ t * s + b * ((y : ℝ) - x - t * s) := by
  rw [regLocal_linear_eq, regLow_transverse_eq]
  simp [vtx]

theorem regLow_exists_walkCost_lt_iff (ω : Config 1) (u v : Vertex 1) (a : ℝ) :
    (∃ p : (latticeGraph 1).Walk u v, (walkCost ω p : ℝ) < a) ↔
      (passageTime ω u v : ℝ) < a := by
  constructor
  · rintro ⟨p, hp⟩
    exact (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p)).trans_lt hp
  · intro h
    let ε := Real.toNNReal ((a - (passageTime ω u v : ℝ)) / 2)
    have hε := sub_pos.mpr h
    have hc : (ε : ℝ) = (a - (passageTime ω u v : ℝ)) / 2 :=
      Real.coe_toNNReal _ (by positivity)
    have hε' : 0 < ε := by exact_mod_cast (show (0 : ℝ) < ε by rw [hc]; positivity)
    obtain ⟨p, hp⟩ := exists_walkCost_lt ω u v hε'
    have hp' : (walkCost ω p : ℝ) < (passageTime ω u v : ℝ) + ε := by exact_mod_cast hp
    exact ⟨p, by linarith only [hp', hc, h]⟩

private theorem regLow_failure_eq (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h c d : ℝ) :
    regLowFailure μ t b s h c d =
      ⋃ x : ℤ, ⋃ y : ℤ, {ω : Config 1 |
        (x : ℝ) ∈ Icc h (h + scaleR μ s t ^ 2) ∧
        (passageTime ω (vtx 0 x) (vtx s y) : ℝ) <
          regLinear μ t b (vtx 0 x) (vtx s y) +
            c * |regTransverse t (vtx 0 x) (vtx s y)| - d} := by
  ext ω
  simp only [regLowFailure, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨x, y, p, hx, hp⟩
    exact ⟨x, y, hx, (regLow_exists_walkCost_lt_iff ω _ _ _).mp ⟨p, by linarith only [hp]⟩⟩
  · rintro ⟨x, y, hx, hp⟩
    obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff ω _ _ _).mpr hp
    exact ⟨x, y, p, hx, by linarith only [hp]⟩

private theorem regLow_measurableSet_failure (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h c d : ℝ) :
    MeasurableSet (regLowFailure μ t b s h c d) := by
  rw [regLow_failure_eq]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_lt (measurable_passageTime_real _ _) measurable_const)

private def regLow_reflection (s : ℕ) : latticeGraph 1 ≃g latticeGraph 1 :=
  (signedPermIso (σ := Equiv.refl _) (s := fun _ => -1) (fun _ => Or.inr rfl)).trans
    (latticeShift (vtx s 0))

private theorem regLow_reflection_vtx (s : ℕ) (a x : ℤ) :
    regLow_reflection s (vtx a x) = vtx ((s : ℤ) - a) (-x) := by
  change signedPerm (Equiv.refl _) (fun _ => -1) (vtx a x) + vtx s 0 = _
  ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord, vtx, sub_eq_neg_add]

/-- Reflection through the middle of the two faces, followed by walk reversal, preserves
the forward displacement and the lower-tail probability. -/
theorem regLow_measure_terminal_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (s : ℕ) (h c d : ℝ) :
    P (regLowTerminalFailure μ t b s h c d) =
      P (regLowFailure μ t b s (-h - scaleR μ s t ^ 2) c d) := by
  have heq : regLowTerminalFailure μ t b s h c d =
      transport (regLow_reflection s) ⁻¹' regLowFailure μ t b s (-h - scaleR μ s t ^ 2) c d := by
    ext ω
    rw [mem_preimage, regLow_failure_eq]
    simp only [regLowTerminalFailure, mem_ofPred_eq, mem_iUnion]
    have hturn (x y : ℤ) :
        (passageTime (transport (regLow_reflection s) ω) (vtx 0 (-y)) (vtx s (-x)) : ℝ) =
          passageTime ω (vtx 0 x) (vtx s y) := by
      rw [passageTime_transport, regLow_reflection_vtx, regLow_reflection_vtx]
      simp only [sub_zero, sub_self, neg_neg]
      rw [passageTime_symm]
    have htrans (x y : ℤ) :
        regTransverse t (vtx 0 (-y)) (vtx s (-x)) = regTransverse t (vtx 0 x) (vtx s y) := by
      simp only [regLow_transverse_eq, Int.cast_neg]
      ring
    have hlin (x y : ℤ) :
        regLinear μ t b (vtx 0 (-y)) (vtx s (-x)) = regLinear μ t b (vtx 0 x) (vtx s y) := by
      simp only [regLow_linear_eq, Int.cast_neg]
      ring
    constructor
    · rintro ⟨x, y, p, hy, hp⟩
      refine ⟨-y, -x, ⟨?_, ?_⟩, ?_⟩
      · rw [Int.cast_neg]
        linarith only [hy.2]
      · rw [Int.cast_neg]
        linarith only [hy.1]
      · rw [hturn, htrans, hlin]
        exact (regLow_exists_walkCost_lt_iff ω _ _ _).mp ⟨p, by linarith only [hp]⟩
    · rintro ⟨x, y, hx, hp⟩
      rcases neg_surjective x with ⟨y', rfl⟩
      rcases neg_surjective y with ⟨x', rfl⟩
      rw [hturn, htrans, hlin] at hp
      obtain ⟨p, hp⟩ := (regLow_exists_walkCost_lt_iff ω _ _ _).mpr hp
      refine ⟨x', y', p, ⟨?_, ?_⟩, by linarith only [hp]⟩
      · have hh := hx.2
        rw [Int.cast_neg] at hh
        linarith only [hh]
      · have hh := hx.1
        rw [Int.cast_neg] at hh
        linarith only [hh]
  rw [heq]
  exact (IsIIDWeights.measurePreserving_transport hP _).measure_preimage
    (regLow_measurableSet_failure μ t b s _ c d).nullMeasurableSet

/-- An interval of real length (w) meets at most (w+2) integer mesh indices. -/
theorem regLow_card_floor_interval (h w : ℝ) (hw : 0 ≤ w) :
    ((Finset.Icc ⌊h⌋ ⌊h + w⌋).card : ℝ) ≤ w + 2 := by
  have hord : ⌊h⌋ ≤ ⌊h + w⌋ + 1 := by
    have hf := Int.floor_mono (show h ≤ h + w by linarith)
    omega
  have hc := Int.card_Icc_of_le _ _ hord
  have hc' : ((Finset.Icc ⌊h⌋ ⌊h + w⌋).card : ℝ) =
      (⌊h + w⌋ : ℤ) + 1 - (⌊h⌋ : ℤ) := by exact_mod_cast hc
  linarith only [hc', Int.floor_le (h+w), Int.lt_floor_add_one h]

end FPPLattice
