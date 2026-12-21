/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalWord
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.OneSided
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-! # Brownian melon path law -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory
open Set
open scoped ENNReal NNReal

/-- The running gap minimum depends continuously on both paths and time,
DOV §4 equation E:W-Gdef. -/
theorem continuous_runningGapMinimum_joint :
    Continuous (fun p : NonnegativePath × NonnegativePath × ℝ≥0 =>
      runningGapMinimum p.1 p.2.1 p.2.2) := by
  -- The integrand is jointly continuous in the two paths, time, and scale.
  apply IsCompact.continuous_sInf (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) 1))
  have heval : Continuous (fun z :
      (NonnegativePath × NonnegativePath × ℝ≥0) × ℝ≥0 =>
      z.1.1 (z.1.2.2 * z.2) - z.1.2.1 (z.1.2.2 * z.2)) := by
    have hf : Continuous (fun z : (NonnegativePath × NonnegativePath × ℝ≥0) × ℝ≥0 => z.1.1) := by
      fun_prop
    have hg : Continuous (fun z : (NonnegativePath × NonnegativePath × ℝ≥0) × ℝ≥0 => z.1.2.1) := by
      fun_prop
    have ht : Continuous (fun z : (NonnegativePath × NonnegativePath × ℝ≥0) × ℝ≥0 => z.1.2.2) := by
      fun_prop
    have hs : Continuous (fun z : (NonnegativePath × NonnegativePath × ℝ≥0) × ℝ≥0 => z.2) := by
      fun_prop
    have htime := ht.mul hs
    exact (continuous_eval.comp (hf.prodMk htime)).sub
      (continuous_eval.comp (hg.prodMk htime))
  exact heval

/-- Both transformed paths vary continuously with their inputs, DOV E:W-Gdef. -/
theorem continuous_adjacentPitmanFirst :
    Continuous (fun p : NonnegativePath × NonnegativePath => adjacentPitmanFirst p.1 p.2) := by
  -- Joint evaluation and the compact minimum give continuity of the uncurried path.
  apply ContinuousMap.continuous_of_continuous_uncurry
  have he : Continuous (fun z : (NonnegativePath × NonnegativePath) × ℝ≥0 => z.1.1 z.2) :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have h0 : Continuous (fun z : (NonnegativePath × NonnegativePath) × ℝ≥0 => z.1.2 0) :=
    (continuous_eval_const 0).comp continuous_fst.snd
  have hm : Continuous (fun z : (NonnegativePath × NonnegativePath) × ℝ≥0 =>
      runningGapMinimum z.1.1 z.1.2 z.2) :=
    continuous_runningGapMinimum_joint.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact (he.sub h0).sub hm

/-- The second transformed path varies continuously with its inputs, DOV E:W-Gdef. -/
theorem continuous_adjacentPitmanSecond :
    Continuous (fun p : NonnegativePath × NonnegativePath => adjacentPitmanSecond p.1 p.2) := by
  -- Apply joint evaluation and the compact minimum to the second formula.
  apply ContinuousMap.continuous_of_continuous_uncurry
  have he : Continuous (fun z : (NonnegativePath × NonnegativePath) × ℝ≥0 => z.1.2 z.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have h0 : Continuous (fun z : (NonnegativePath × NonnegativePath) × ℝ≥0 => z.1.1 0) :=
    (continuous_eval_const 0).comp continuous_fst.fst
  have hm : Continuous (fun z : (NonnegativePath × NonnegativePath) × ℝ≥0 =>
      runningGapMinimum z.1.1 z.1.2 z.2) :=
    continuous_runningGapMinimum_joint.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact (he.sub h0).add hm

/-- An adjacent update is continuous in the ensemble, DOV E:red-decomp. -/
theorem continuous_adjacentPitmanUpdate {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    Continuous (adjacentPitmanUpdate i hi) := by
  -- Each coordinate is one of the two continuous transforms or an unchanged row.
  apply continuous_pi
  intro j
  have hp : Continuous (fun f : Fin n → NonnegativePath => (f i, f ⟨i.val + 1, hi⟩)) :=
    (continuous_apply i).prodMk (continuous_apply _)
  by_cases h1 : j = i
  · subst j
    simp_rw [adjacentPitmanUpdate_first]
    exact continuous_adjacentPitmanFirst.comp hp
  · by_cases h2 : j = (⟨i.val + 1, hi⟩ : Fin n)
    · subst j
      simp_rw [adjacentPitmanUpdate_second]
      exact continuous_adjacentPitmanSecond.comp hp
    · simp only [adjacentPitmanUpdate_other i j hi _ h1 h2]
      exact continuous_apply j

/-- Every finite word of adjacent updates acts continuously, DOV E:red-decomp. -/
theorem continuous_pitmanWordAction {n : ℕ} (w : List ℕ) :
    Continuous (pitmanWordAction (n := n) w) := by
  -- Induct in the order of the left fold and compose the next update.
  induction w with
  | nil => exact continuous_id
  | cons i w ih =>
    have hs : Continuous (pitmanStep (n := n) i) := by
      by_cases h : i + 1 < n
      · have heq : pitmanStep (n := n) i = adjacentPitmanUpdate ⟨i, by omega⟩ h := by
          funext f
          simp only [pitmanStep, dite_eq_left h]
        rw [heq]
        exact continuous_adjacentPitmanUpdate _ h
      · have heq : pitmanStep (n := n) i = id := by
          funext f
          simp only [pitmanStep, dite_eq_right h, id_eq]
        rw [heq]
        exact continuous_id
    exact ih.comp hs

/-- The canonical finite melon action is continuous, DOV E:sWf-melon. -/
theorem continuous_pitmanCanonicalAction {n : ℕ} :
    Continuous (pitmanCanonicalAction (n := n)) := by
  -- The canonical action is the action of its triangular word.
  exact continuous_pitmanWordAction _

/-- The standard one-sided Wiener path law, characterized by `existsUnique_isBrownianReal_eval`. -/
noncomputable def standardWienerPathLaw : ProbabilityMeasure NonnegativePath :=
  Classical.choose existsUnique_isBrownianReal_eval

/-- The selected path law has the Brownian characterization of `existsUnique_isBrownianReal_eval`. -/
theorem standardWienerPathLaw_isBrownian :
    ProbabilityTheory.IsBrownianReal (fun t w => w t) (standardWienerPathLaw : Measure
      NonnegativePath) := by
  -- Select the witness supplied by the accepted existence theorem.
  exact (Classical.choose_spec existsUnique_isBrownianReal_eval).1

/-- The finite independent Wiener row law, including the empty product, DOV SS:brownian. -/
noncomputable def brownianRowLaw (n : ℕ) : ProbabilityMeasure (Fin n → NonnegativePath) :=
  ⟨Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath)), inferInstance⟩

/-- The Brownian melon is the canonical action applied to independent Wiener paths, DOV SS:brownian. -/
noncomputable def brownianMelonLaw (n : ℕ) : ProbabilityMeasure (Fin n → NonnegativePath) :=
  (brownianRowLaw n).map pitmanCanonicalAction

/-- Independent standard Wiener rows have the Brownian melon law after the canonical action,
DOV SS:brownian, by `iIndepFun.hasLaw_pi` and `HasLaw.fun_comp`. -/
theorem hasLaw_pitmanCanonicalAction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → NonnegativePath)
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (standardWienerPathLaw : Measure NonnegativePath) P)
    (hind : ProbabilityTheory.iIndepFun X P) :
    ProbabilityTheory.HasLaw (fun ω => pitmanCanonicalAction (fun i => X i ω))
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)) P := by
  -- The finite product identity gives the joint row law, also for no rows.
  have hrows := hind.hasLaw_pi hX
  -- Push that law forward by the continuous canonical action.
  have hmap : ProbabilityTheory.HasLaw (pitmanCanonicalAction (n := n))
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath))
      (brownianRowLaw n : Measure (Fin n → NonnegativePath)) := by
    exact ProbabilityTheory.hasLaw_map continuous_pitmanCanonicalAction.measurable.aemeasurable
  exact hmap.fun_comp hrows

end PathLaws.DL

end
