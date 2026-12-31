/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorThin
import LeanPool.FPPFluctuations.Lattice.PowMinLaw
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Extend the minimum-mixture cylinder comparison to a free passage event. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology symmDiff

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem powRate_thin_real_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1) (E : Set (Config 1)) (hE : MeasurableSet E) :
    (corThinLaw F A α).real E ≤
      Real.exp ((A.card : ℝ) * (α.val : ℝ) ^ 2 / 2) * Real.sqrt (P.real E) := by
  classical
  let Q := corThinLaw F A α
  let C := Real.exp ((A.card : ℝ) * (α.val : ℝ) ^ 2 / 2)
  let cylinders := measurableCylinders (fun _ : Edge 1 => ℝ≥0)
  have hcyl : IsSetRing cylinders :=
    ⟨empty_mem_measurableCylinders _, fun _ _ => union_mem_measurableCylinders,
      fun _ _ => sdiff_mem_measurableCylinders⟩
  have hcover : ∃ D : Set (Set (Config 1)), D.Countable ∧ D ⊆ cylinders ∧ (P + Q) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, ?_, by simp⟩
    rw [singleton_subset_iff]
    exact univ_mem_measurableCylinders (fun _ : Edge 1 => ℝ≥0)
  have hgen : (inferInstance : MeasurableSpace (Config 1)) = MeasurableSpace.generateFrom cylinders
    :=
    generateFrom_measurableCylinders.symm
  have happrox (ε : ℝ) (hε : 0 < ε) : Q.real E ≤ C * Real.sqrt (P.real E + ε) + ε := by
    obtain ⟨T, hT, happ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := P + Q) hcyl hcover hgen hE (ENNReal.ofReal_pos.mpr hε)
    have hTm := MeasurableSet.of_mem_measurableCylinders hT
    have hsum : (P + Q).real (T ∆ E) < ε := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr happ
    rw [measureReal_def, add_apply, ENNReal.toReal_add (measure_ne_top P _)
      (measure_ne_top Q _), ← measureReal_def, ← measureReal_def] at hsum
    have hPε : P.real T ≤ P.real E + ε := by
      have hh := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ :=
        P) hTm.nullMeasurableSet hE.nullMeasurableSet)).2
      linarith only [hh, hsum, measureReal_nonneg (μ := Q) (s := T ∆ E)]
    have hQε : Q.real E ≤ Q.real T + ε := by
      have hh := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff (μ :=
        Q) hTm.nullMeasurableSet hE.nullMeasurableSet)).1
      linarith only [hh, hsum, measureReal_nonneg (μ := P) (s := T ∆ E)]
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders T).mp hT
    have hcomp := pow_measure_cylinder_le_of_minMix F α.val α.property.2 A I U hU
    have hcoord :
        (Measure.infinitePi (fun i : Edge 1 => if i ∈ A then powMinMix F α.val else F)) = Q := by
      simp only [Q, corThinLaw, powMinMix, corMinLaw]
    rw [hcoord, ← IsIIDWeights.eq_infinitePi hP] at hcomp
    have hreal := ENNReal.toReal_mono (by finiteness) hcomp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← measureReal_def] at hreal
    have hcard : ((I.filter fun i => i ∈ A).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
    have hexp : Real.exp (((I.filter fun i => i ∈ A).card : ℝ) * (α.val : ℝ) ^ 2 / 2) ≤ C := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) (by
        norm_num)
    exact hQε.trans (add_le_add (hreal.trans (mul_le_mul hexp (Real.sqrt_le_sqrt hPε)
      (Real.sqrt_nonneg _) (Real.exp_nonneg _))) le_rfl)
  have hlim : Tendsto (fun ε : ℝ => C * Real.sqrt (P.real E + ε) + ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (C * Real.sqrt (P.real E))) := by
    have ht : Continuous (fun ε : ℝ => C * Real.sqrt (P.real E + ε) + ε) := by fun_prop
    have ht' := (ht.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
    simpa only [ContinuousWithinAt, add_zero] using ht'
  exact ge_of_tendsto hlim ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).mono happrox)

theorem powRate_undo_min_thinning (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1) (E : Set (Config 1)) (hE : MeasurableSet E)
    {B : ℝ} (h : ENNReal.ofReal (Real.exp (-B)) ≤ corThinLaw F A α E) :
    ENNReal.ofReal (Real.exp (-(2 * B + A.card * (α.val : ℝ) ^ 2))) ≤ P E := by
  let V := (A.card : ℝ) * (α.val : ℝ) ^ 2
  have hh := ENNReal.toReal_mono (measure_ne_top (corThinLaw F A α) _) h
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def] at hh
  have hcmp := hh.trans (powRate_thin_real_le F P hP A α E hE)
  have hsqrt : Real.exp (-B) / Real.exp (V / 2) ≤ Real.sqrt (P.real E) :=
    (div_le_iff₀ (Real.exp_pos (V / 2))).mpr (by
      rw [mul_comm (Real.sqrt (P.real E))]
      exact hcmp)
  rw [← Real.exp_sub] at hsqrt
  have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) hsqrt 2
  rw [Real.sq_sqrt measureReal_nonneg, ← Real.exp_natCast_mul] at hsq
  have he : (2 : ℝ) * (-B - V / 2) = -(2 * B + V) := by ring
  norm_num only [Nat.cast_ofNat] at hsq
  rw [he] at hsq
  exact (ENNReal.ofReal_le_ofReal hsq).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _))

end FPPLattice
