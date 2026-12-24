/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.Moments
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite geometric walks as prefixes of one countable iid sequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The law of a finite vector of independent geometric increments. -/
noncomputable def geometricSteps (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ => geometricStep

/-- The sum of the centered geometric increments before time `j`. -/
def geometricWalk {n : ℕ} (w : Fin n → ℕ) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < j then centeredStep (w i) else 0

instance geometricSteps_prob (n : ℕ) : IsProbabilityMeasure (geometricSteps n) := by
  unfold geometricSteps
  infer_instance

theorem geometricWalk_full {n : ℕ} (w : Fin n → ℕ) :
    geometricWalk w n = ∑ i : Fin n, centeredStep (w i) := by
  simp only [geometricWalk, Fin.isLt, ite_true]

theorem geometricWalk_measurable {n : ℕ} (j : ℕ) :
    Measurable (fun w : Fin n → ℕ => geometricWalk w j) :=
  measurable_of_countable _

theorem geometricStep_memLp_two : MemLp centeredStep 2 geometricStep :=
  (memLp_two_iff_integrable_sq measurable_centeredStep.aestronglyMeasurable).2
    geometricStep_moments.2.2.2.2.1

theorem geometricStep_variance : Var[centeredStep; geometricStep] = 2 := by
  rw [variance_eq_integral measurable_centeredStep.aemeasurable, geometricStep_moments.2.2.2.1]
  simpa only [sub_zero] using geometricStep_moments.2.2.2.2.2.1

theorem geometricWalk_secondMoment (n : ℕ) :
    (∫ w, geometricWalk w n ^ 2 ∂geometricSteps n) = 2 * n := by
  simp_rw [geometricWalk_full]
  have hmean : (∫ w : Fin n → ℕ, ∑ i : Fin n, centeredStep (w i) ∂geometricSteps n) = 0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      have hp : MeasurePreserving (fun w : Fin n → ℕ => w i) (geometricSteps n) geometricStep :=
        measurePreserving_eval (fun _ : Fin n => geometricStep) i
      rw [← integral_map hp.measurable.aemeasurable measurable_centeredStep.aestronglyMeasurable,
        hp.map_eq]
      exact geometricStep_moments.2.2.2.1
    · intro i _
      have hi : Integrable centeredStep geometricStep := geometricStep_moments.2.2.1
      exact (measurePreserving_eval (fun _ : Fin n => geometricStep)
        i).integrable_comp_of_integrable hi
  have hv := variance_sum_pi (μ := fun _ : Fin n => geometricStep)
    (X := fun _ => centeredStep) fun _ => geometricStep_memLp_two
  simp only [geometricStep_variance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hv
  change Var[∑ i : Fin n, fun w : Fin n → ℕ => centeredStep (w i); geometricSteps n] = _ at hv
  rw [variance_eq_integral] at hv
  · simpa only [Finset.sum_apply, hmean, sub_zero, mul_comm] using hv
  · exact (measurable_of_countable (∑ i : Fin n, fun w : Fin n → ℕ =>
      centeredStep (w i))).aemeasurable

theorem geometricWalk_memLp_two (n : ℕ) :
    MemLp (fun w : Fin n → ℕ => geometricWalk w n) 2 (geometricSteps n) := by
  simp_rw [geometricWalk_full]
  exact memLp_finsetSum _ fun i _ =>
    geometricStep_memLp_two.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => geometricStep) i)

/-- The infinite product law of independent geometric increments. -/
noncomputable def geometricSequence : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ => geometricStep

instance geometricSequence_prob : IsProbabilityMeasure geometricSequence := by
  unfold geometricSequence
  infer_instance

/-- The centered geometric increment at coordinate `i`. -/
def geometricCoordinate (i : ℕ) (w : ℕ → ℕ) : ℝ := centeredStep (w i)

theorem geometricCoordinate_measurable (i : ℕ) : Measurable (geometricCoordinate i) :=
  measurable_centeredStep.comp (measurable_pi_apply i)

theorem geometricCoordinate_indep : iIndepFun geometricCoordinate geometricSequence :=
  iIndepFun_infinitePi (X := fun _ => centeredStep) fun _ => measurable_centeredStep

theorem measurePreserving_geometric_eval (i : ℕ) :
    MeasurePreserving (fun w : ℕ → ℕ => w i) geometricSequence geometricStep :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => geometricStep) i

theorem measurePreserving_geometric_prefix (n : ℕ) :
    MeasurePreserving (fun w : ℕ → ℕ => fun i : Fin n => w i.val)
      geometricSequence (geometricSteps n) := by
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val), ?_⟩
  rw [geometricSequence, geometricSteps, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

/-- The sum of the first `n` centered geometric increments of the infinite sequence. -/
def geometricPrefix (n : ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, geometricCoordinate i w

theorem geometricPrefix_eq_walk (n : ℕ) (w : ℕ → ℕ) :
    geometricPrefix n w = geometricWalk (fun i : Fin n => w i.val) n := by
  rw [geometricPrefix, geometricWalk_full, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem geometricPrefix_measurable (n : ℕ) : Measurable (geometricPrefix n) :=
  Finset.measurable_sum _ fun i _ => geometricCoordinate_measurable i

end KPZDirectedLandscape.KPZFixedPoint
