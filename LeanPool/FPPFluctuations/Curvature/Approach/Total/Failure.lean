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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Tests
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Probability of a majority of failed tests and the selection of a common good radius. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FPPCurvature

open CurvatureVariance

open Classical in
theorem encounter_has_common_good_radius {ι : Type*} (R : Finset ι) (Q G : R → Prop)
    (hQ : 4 * (R.attach.filter fun j => ¬ Q j).card ≤ R.card)
    (hG : (R.attach.filter fun j => ¬G j).card < (R.card + 1) / 2) :
    ∃ j : R, Q j ∧ G j := by
  by_contra! h
  have H : R.attach ⊆ (R.attach.filter fun j => ¬Q j) ∪ (R.attach.filter fun j => ¬G j) := by
    intro j hj
    by_cases hq : Q j
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, h j hq⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, hq⟩))
  have hh := (Finset.card_le_card H).trans (Finset.card_union_le _ _)
  rw [Finset.card_attach] at hh
  omega

open Classical in
theorem measure_encounter_majority_fail {ι : Type*} (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (R : Finset ι) (S : R → Set (Edge 1)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (G : R → Set (Config 1)) (hGm : ∀ i, MeasurableSet (G i))
    (hGl : ∀ i, IsDeterminedOutside (S i)ᶜ (G i))
    {a D n : ℝ} (ha : 0 < a) (hD : 0 < D) (hn : 1 ≤ n) (hR : a * Real.log n ≤ R.card)
    (hG : ∀ i, ENNReal.ofReal (1 - Real.exp (-2 * (Real.log 2 + D / a))) ≤ P (G i)) :
    P {ω | (R.card + 1) / 2 ≤ (R.attach.filter fun i => ω ∈ (G i)ᶜ).card} ≤ ENNReal.ofReal (n ^
      (-D)) := by
  let ξ := Real.exp (-2 * (Real.log 2 + D / a))
  have hξ₀ : 0 < ξ := Real.exp_pos _
  have hξ₁ : ξ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith only [hp, div_pos hD ha])
  have hg (i : R) : P (G i)ᶜ ≤ ENNReal.ofReal ξ := by
    rw [measure_compl (hGm _) (measure_ne_top P _), measure_univ]
    have hh := tsub_le_tsub_left (hG i) (1 : ℝ≥0∞)
    refine hh.trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hξ₁)]
    congr 1
    ring
  have hloc (i : R) : IsDeterminedOutside (S i)ᶜ (G i)ᶜ := fun x y h => not_congr (hGl i x y h)
  have H := measure_encounter_test_failures_le F P hP R ((R.card + 1) / 2) S hS
    (fun i => (G i)ᶜ) (fun i => (hGm i).compl) hloc _ hg
  refine le_trans ?_ (le_trans H ?_)
  · apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    convert hω using 2
    apply Finset.filter_congr_decidable
  · have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    rw [← htwo, ← ENNReal.ofReal_pow (show 0 ≤ (2 : ℝ) by positivity), ← ENNReal.ofReal_pow hξ₀.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let m := (R.card + 1) / 2
    change (2 : ℝ) ^ R.card * ξ ^ m ≤ n ^ (-D)
    have hm : (R.card : ℝ) ≤ 2 * m := by exact_mod_cast (show R.card ≤ 2 * m by dsimp [m]; omega)
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), show ξ = Real.exp _ from rfl,
      ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul, ← Real.exp_add, Real.rpow_def_of_pos (zero_lt_one.trans_le hn)]
    apply Real.exp_le_exp.mpr
    have h₀ : 0 ≤ Real.log 2 + D / a :=
      add_nonneg (Real.log_nonneg (by norm_num)) (div_nonneg hD.le ha.le)
    have h₁ := mul_le_mul_of_nonneg_right hm h₀
    have h₂ := mul_le_mul_of_nonneg_left hR (div_nonneg hD.le ha.le)
    have he : D / a * (a * Real.log n) = D * Real.log n := by field_simp
    rw [he] at h₂
    linarith only [h₁, h₂]

end FPPCurvature
