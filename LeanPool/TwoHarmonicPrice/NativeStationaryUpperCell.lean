/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeBrownianStationaryPath
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Stationary Brownian law for the actual tilted two-dimensional cell -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set TopologicalSpace
open scoped NNReal Matrix

namespace C201.AppendixB

/-- Gives the real vector with visible and transverse cell coordinates. -/
abbrev CellVector :=
  Fin 2 → ℝ

/-- The visible angle has period `2π`; the transverse circle has period `L`. -/
def upperCellPeriod (L : ℝ) : Fin 2 → ℝ :=
  ![2 * Real.pi, L]

/-- Gives the product torus with visible period 2π and transverse period L. -/
abbrev UpperCellTorus (L : ℝ) :=
  LiftedPathTorus (upperCellPeriod L)
/-- Pairs an initial cell torus point with a based continuous lifted path. -/
abbrev UpperCellTrajectory (L : ℝ) := UpperCellTorus L × HalfLinePath CellVector

-- Use the product measurable space in the stationary sampling construction.
attribute [local instance high] Prod.instMeasurableSpace

theorem upperCellPeriod_pos (L : ℝ) [hL : Fact (0 < L)] (i : Fin 2) :
    0 < upperCellPeriod L i := by
  fin_cases i
  · simpa [upperCellPeriod] using mul_pos (by norm_num : 0 < (2 : ℝ)) Real.pi_pos
  · simpa [upperCellPeriod] using hL.out

/-- Supplies the entire cell torus as a nonempty compact set. -/
def upperCellPositiveCompacts (L : ℝ) [Fact (0 < L)] : PositiveCompacts (UpperCellTorus L) := by
  let : ∀ i : Fin 2, Fact (0 < upperCellPeriod L i) := fun i => ⟨upperCellPeriod_pos L i⟩
  exact ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance upperCellTrajectory_polish (L : ℝ) [Fact (0 < L)] :
    PolishSpace (UpperCellTrajectory L) := by
  let _ : ∀ i : Fin 2, Fact (0 < upperCellPeriod L i) := fun i => ⟨upperCellPeriod_pos L i⟩
  let _ : PolishSpace C(ℝ≥0, CellVector) := by constructor
  let _ : PolishSpace (HalfLinePath CellVector) :=
    (isClosed_eq (continuous_eval_const (0 : ℝ≥0))
        (continuous_const (y := (0 : CellVector)))).polishSpace
  let _ : ∀ i : Fin 2, PolishSpace (AddCircle (upperCellPeriod L i)) := fun i => by
    constructor
  infer_instance

/-- Normalized additive Haar probability on the specified two actual circles. -/
def upperCellHaar (L : ℝ) [Fact (0 < L)] : Measure (UpperCellTorus L) :=
  addHaarMeasure (upperCellPositiveCompacts L)

instance upperCellHaar_probability (L : ℝ) [Fact (0 < L)] :
    IsProbabilityMeasure (upperCellHaar L) :=
  ⟨by
    unfold upperCellHaar
    exact addHaarMeasure_self (K₀ := upperCellPositiveCompacts L)⟩

instance upperCellHaar_leftInvariant (L : ℝ) [Fact (0 < L)] :
    (upperCellHaar L).IsAddLeftInvariant := by
  unfold upperCellHaar
  infer_instance

/-- The literal factor acting on the two independent unit Brownian coordinates. -/
def upperCellFactor (mprime eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt eps, Real.sqrt mprime; 0, Real.sqrt mprime]

/-- The diffusion matrix with convention `d[g,g]ₜ = 2 A dt`. -/
def upperCellMobility (mprime eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![mprime + eps, mprime; mprime, mprime]

theorem upperCellFactor_covariance {mprime eps : ℝ} (hm : 0 ≤ mprime) (he : 0 ≤ eps) :
    upperCellFactor mprime eps * (upperCellFactor mprime eps)ᵀ =
      upperCellMobility mprime eps := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperCellFactor, upperCellMobility, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two,
      Real.sq_sqrt hm, Real.sq_sqrt he, add_comm]

/-- Complete drifted increments formed from two independent scalar trajectories. -/
def upperCellDriftedPath (b mprime eps : ℝ) (p : ScalarBrownianPath × ScalarBrownianPath) :
    HalfLinePath CellVector :=
  ⟨⟨fun t i =>
      b * (t : ℝ) + Real.sqrt 2 * ((upperCellFactor mprime eps).mulVec ![p.1.1 t, p.2.1 t]) i,
      by
      apply continuous_pi
      intro i
      fin_cases i
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperCellFactor, Pi.add_def,
          Pi.mul_def] using
          ((continuous_const.mul NNReal.continuous_coe).add
              (continuous_const.mul
                ((continuous_const.mul p.1.1.continuous).add
                  (continuous_const.mul p.2.1.continuous))) :
            Continuous fun t : ℝ≥0 =>
              b * (t : ℝ) +
                Real.sqrt 2 * (Real.sqrt eps * p.1.1 t + Real.sqrt mprime * p.2.1 t))
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperCellFactor, Pi.add_def,
          Pi.mul_def] using
          ((continuous_const.mul NNReal.continuous_coe).add
              (continuous_const.mul (continuous_const.mul p.2.1.continuous)) :
            Continuous fun t : ℝ≥0 =>
              b * (t : ℝ) + Real.sqrt 2 * (Real.sqrt mprime * p.2.1 t))⟩,
    by
    funext i
    change
      b * ((0 : ℝ≥0) : ℝ) +
          Real.sqrt 2 * ((upperCellFactor mprime eps).mulVec ![p.1.1 0, p.2.1 0]) i =
        0
    fin_cases i <;> simp [p.1.2, p.2.2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

@[simp]
theorem upperCellDriftedPath_eval (b mprime eps : ℝ)
    (p : ScalarBrownianPath × ScalarBrownianPath) (t : ℝ≥0) (i : Fin 2) :
    (upperCellDriftedPath b mprime eps p).1 t i =
      b * (t : ℝ) +
        Real.sqrt 2 * ((upperCellFactor mprime eps).mulVec ![p.1.1 t, p.2.1 t]) i :=
  rfl

@[fun_prop]
theorem measurable_upperCellDriftedPath (b mprime eps : ℝ) :
    Measurable (upperCellDriftedPath b mprime eps) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  change
    Measurable fun p : ScalarBrownianPath × ScalarBrownianPath =>
      (upperCellDriftedPath b mprime eps p).1 t i
  have h : Measurable (fun p : ScalarBrownianPath => p.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_subtype_coe
  have h₀ : Measurable (fun p : ScalarBrownianPath × ScalarBrownianPath => p.1.1 t) :=
    h.comp measurable_fst
  have h₁ : Measurable (fun p : ScalarBrownianPath × ScalarBrownianPath => p.2.1 t) :=
    h.comp measurable_snd
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperCellFactor, Function.comp_def,
      Pi.add_def] using
      (measurable_const.add
          ((h₀.const_mul (Real.sqrt eps) |>.add (h₁.const_mul (Real.sqrt mprime))).const_mul
            (Real.sqrt 2)) :
        Measurable fun p : ScalarBrownianPath × ScalarBrownianPath =>
          b * (t : ℝ) + Real.sqrt 2 * (Real.sqrt eps * p.1.1 t + Real.sqrt mprime * p.2.1 t))
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperCellFactor, Function.comp_def,
      Pi.add_def] using
      (measurable_const.add ((h₁.const_mul (Real.sqrt mprime)).const_mul (Real.sqrt 2)) :
        Measurable fun p : ScalarBrownianPath × ScalarBrownianPath =>
          b * (t : ℝ) + Real.sqrt 2 * (Real.sqrt mprime * p.2.1 t))

theorem upperCellDriftedPath_shift (b mprime eps : ℝ) (s : ℝ≥0)
    (p : ScalarBrownianPath × ScalarBrownianPath) :
    halfLineIncrementShift s (upperCellDriftedPath b mprime eps p) =
      upperCellDriftedPath b mprime eps
        (Prod.map (halfLineIncrementShift s) (halfLineIncrementShift s) p) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperCellFactor] <;> ring

/-- The drifted lift and its start are formed from the ordinary product law,
so the start is Haar and independent of both complete Brownian trajectories. -/
def upperCellStationaryLaw (L b mprime eps : ℝ) [Fact (0 < L)]
    (W : Measure ScalarBrownianPath) : Measure (UpperCellTrajectory L) :=
  (upperCellHaar L).prod ((W.prod W).map (upperCellDriftedPath b mprime eps))

theorem upperCellStationaryLaw_pushforward (L b mprime eps : ℝ) [Fact (0 < L)]
    (W : Measure ScalarBrownianPath) [IsProbabilityMeasure W] :
    upperCellStationaryLaw L b mprime eps W =
      ((upperCellHaar L).prod (W.prod W)).map
        (Prod.map id (upperCellDriftedPath b mprime eps)) := by
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_upperCellDriftedPath _ _ _),
    Measure.map_id]
  rfl

theorem upperCellStationaryLaw_probability (L b mprime eps : ℝ) [Fact (0 < L)]
    (W : Measure ScalarBrownianPath) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (upperCellStationaryLaw L b mprime eps W) := by
  let _ : IsProbabilityMeasure ((W.prod W).map (upperCellDriftedPath b mprime eps)) :=
    Measure.isProbabilityMeasure_map_iff
        (measurable_upperCellDriftedPath b mprime eps).aemeasurable |>.2
      inferInstance
  unfold upperCellStationaryLaw
  infer_instance

/-- Actual forward flow with literal quotient and full winding readback. -/
def upperCellPhysicalFlow (L : ℝ) : Flow ℝ≥0 (UpperCellTrajectory L) :=
  halfLinePhysicalFlow (liftedPathTorusQuotient _) (continuous_liftedPathTorusQuotient _)

private theorem measurePreserving_upperCellIncrementShift (b mprime eps : ℝ)
    {W : Measure ScalarBrownianPath}
    (hW : IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) W) (s : ℝ≥0) :
    let ν := (W.prod W).map (upperCellDriftedPath b mprime eps)
    MeasurePreserving (halfLineIncrementShift s) ν ν := by
  let _ : IsProbabilityMeasure W := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g := halfLineIncrementShift (E := ℝ) s
  let G := halfLineIncrementShift (E := CellVector) s
  let F := upperCellDriftedPath b mprime eps
  have hg := measurePreserving_basedBrownianShift hW s
  have hG : Measurable G := (continuous_halfLineIncrementShift_fixed s).measurable
  have hF : Measurable F := measurable_upperCellDriftedPath b mprime eps
  have hprod : (W.prod W).map (Prod.map g g) = W.prod W := by
    rw [← Measure.map_prod_map W W hg.measurable hg.measurable, hg.map_eq]
  refine ⟨hG, ?_⟩
  change ((W.prod W).map F).map G = (W.prod W).map F
  rw [Measure.map_map hG hF]
  have hcomp : G ∘ F = F ∘ Prod.map g g := funext (upperCellDriftedPath_shift b mprime eps s)
  rw [hcomp, ← Measure.map_map hF (hg.measurable.prodMap hg.measurable), hprod]

/-- Every fixed positive shift preserves the full tilted torus path law. -/
theorem measurePreserving_upperCellPhysicalFlow (L b mprime eps : ℝ) [Fact (0 < L)]
    {W : Measure ScalarBrownianPath}
    (hW : IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) W) (s : ℝ≥0) :
    MeasurePreserving (upperCellPhysicalFlow L s) (upperCellStationaryLaw L b mprime eps W)
      (upperCellStationaryLaw L b mprime eps W) := by
  let η := upperCellHaar L
  let ν := (W.prod W).map (upperCellDriftedPath b mprime eps)
  let q := liftedPathTorusQuotient (upperCellPeriod L)
  let f := fun g : HalfLinePath CellVector => q (g.1 s)
  let _ : IsProbabilityMeasure W := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map_iff
        (measurable_upperCellDriftedPath b mprime eps).aemeasurable |>.2
      inferInstance
  have hf : Measurable f :=
    (continuous_liftedPathTorusQuotient _).measurable.comp
      ((ContinuousMap.measurable_eval s).comp measurable_subtype_coe)
  have ht := measurePreserving_independentHaarTranslate η ν hf
  have hs := measurePreserving_upperCellIncrementShift b mprime eps hW s
  have hi :
    MeasurePreserving (Prod.map id (halfLineIncrementShift s)) (η.prod ν) (η.prod ν) := by
    refine ⟨measurable_id.prodMap hs.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hs.measurable, Measure.map_id, hs.map_eq]
  exact hi.comp ht

end C201.AppendixB
