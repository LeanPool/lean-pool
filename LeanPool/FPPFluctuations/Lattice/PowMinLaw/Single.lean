/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Single-coordinate min resampling

The minimum of two independent weights has a law dominated by twice the parent law
even when the parent law has atoms. Mixing this minimum law with the parent law
gives the single-coordinate second moment used in `power.tex:702–709` and
`corridors.tex:218–227`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance
open scoped NNReal ENNReal

namespace FPPLattice

/-- With weight `α`, replace a sample from `F` by its minimum with an independent sample. -/
@[expose] noncomputable def powMinMix (F : Measure ℝ≥0) (α : ℝ≥0) : Measure ℝ≥0 :=
  (1 - (α : ℝ≥0∞)) • F + (α : ℝ≥0∞) • (F.prod F).map (fun xy => min xy.1 xy.2)

private theorem measurable_min_pair :
    Measurable (fun xy : ℝ≥0 × ℝ≥0 => min xy.1 xy.2) :=
  (continuous_fst.min continuous_snd).measurable

private theorem min_pair_map_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    (F.prod F).map (fun xy => min xy.1 xy.2) ≤ (2 : ℝ≥0∞) • F := by
  refine Measure.le_iff.2 fun s hs => ?_
  have hsub : (fun xy : ℝ≥0 × ℝ≥0 => min xy.1 xy.2) ⁻¹' s ⊆
      Prod.fst ⁻¹' s ∪ Prod.snd ⁻¹' s := by
    rintro ⟨x, y⟩ hxy
    rcases le_total x y with h | h
    · exact Or.inl (by simpa only [mem_preimage, min_eq_left h] using hxy)
    · exact Or.inr (by simpa only [mem_preimage, min_eq_right h] using hxy)
  rw [Measure.map_apply measurable_min_pair hs]
  calc
    (F.prod F) _ ≤ (F.prod F) (Prod.fst ⁻¹' s ∪ Prod.snd ⁻¹' s) := measure_mono hsub
    _ ≤ (F.prod F) (Prod.fst ⁻¹' s) + (F.prod F) (Prod.snd ⁻¹' s) := measure_union_le _ _
    _ = ((2 : ℝ≥0∞) • F) s := by
      rw [← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_snd hs,
        (measurePreserving_fst (μ := F) (ν := F)).map_eq,
        (measurePreserving_snd (μ := F) (ν := F)).map_eq, smul_apply, smul_eq_mul, two_mul]

/-- Min resampling preserves total mass for a probability law and a mixing weight at most one. -/
theorem powMinMix_isProbabilityMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (α : ℝ≥0) (hα : α ≤ 1) : IsProbabilityMeasure (powMinMix F α) := by
  have ha : (α : ℝ≥0∞) ≤ 1 := by exact_mod_cast hα
  refine ⟨?_⟩
  rw [powMinMix, add_apply, smul_apply, smul_apply,
    Measure.map_apply measurable_min_pair MeasurableSet.univ, preimage_univ]
  simp only [measure_univ, smul_eq_mul, mul_one, tsub_add_cancel_of_le ha]

private theorem min_mix_density_sq_le {a f : ℝ≥0∞} (ha : a ≤ 1) (hf : f ≤ 2) :
    (1 - a + a * f) ^ 2 ≤ (1 - a) ^ 2 + (2 * a) * f := by
  have hf2 : f ^ 2 ≤ 2 * f := by
    rw [sq]
    exact mul_le_mul_left hf f
  calc
    (1 - a + a * f) ^ 2 =
        (1 - a) ^ 2 + 2 * (1 - a) * a * f + a ^ 2 * f ^ 2 := by ring
    _ ≤ (1 - a) ^ 2 + 2 * (1 - a) * a * f + a ^ 2 * (2 * f) := by
      gcongr
    _ = (1 - a) ^ 2 + (2 * a) * f := by
      have hsum : 1 - a + a = 1 := tsub_add_cancel_of_le ha
      calc
        _ = (1 - a) ^ 2 + (2 * a) * f * (1 - a + a) := by ring
        _ = _ := by rw [hsum, mul_one]

private theorem min_mix_moment_constant (α : ℝ≥0) (ha : (α : ℝ≥0∞) ≤ 1) :
    (1 - (α : ℝ≥0∞)) ^ 2 + 2 * (α : ℝ≥0∞) = ENNReal.ofReal (1 + (α : ℝ)^2) := by
  have hb : (1 - (α : ℝ≥0∞)) ≤ 1 := tsub_le_self
  have hb' : (1 - (α : ℝ≥0∞)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hc : (1 - (α : ℝ≥0∞)) ^ 2 ≠ ∞ := ENNReal.pow_ne_top hb'
  have hd : 2 * (α : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hc, hd⟩)
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add hc hd, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.toReal_ofNat]
  ring

/-- The mixture has a measurable density of second moment at most `1 + α²`. -/
theorem powMinMix_exists_density (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ g : ℝ≥0 → ℝ≥0∞, Measurable g ∧ powMinMix F α = F.withDensity g ∧
      (∫⁻ x, g x ^ 2 ∂F) ≤ ENNReal.ofReal (1 + (α : ℝ) ^ 2) := by
  let M := (F.prod F).map (fun xy => min xy.1 xy.2)
  have hM : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff
    measurable_min_pair.aemeasurable).2 inferInstance
  have hdom : M ≤ (2 : ℝ≥0∞) • F := min_pair_map_le F
  have hac : M ≪ F := hdom.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  let f := M.rnDeriv F
  have hf : Measurable f := M.measurable_rnDeriv F
  have hf_le : f ≤ᵐ[F] (fun _ => 2) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const, ← smul_eq_mul,
      ← smul_apply]
    exact hdom s
  have hf_int : (∫⁻ x, f x ∂F) = 1 := (Measure.lintegral_rnDeriv hac).trans measure_univ
  let a : ℝ≥0∞ := α
  have ha : a ≤ 1 := by
    change (α : ℝ≥0∞) ≤ 1
    exact_mod_cast hα
  refine ⟨fun x => 1 - a + a * f x, measurable_const.add (hf.const_mul a), ?_, ?_⟩
  · have hg : (fun x => 1 - a + a * f x) = (fun _ => 1 - a) + a • f := rfl
    rw [hg, withDensity_add_left measurable_const, withDensity_const, withDensity_smul a hf,
      Measure.withDensity_rnDeriv_eq _ _ hac]
    rfl
  · calc
      (∫⁻ x, (1 - a + a * f x) ^ 2 ∂F) ≤
          ∫⁻ x, (1 - a) ^ 2 + (2 * a) * f x ∂F := by
        apply lintegral_mono_ae
        filter_upwards [hf_le] with x hx using min_mix_density_sq_le ha hx
      _ = (1 - a) ^ 2 + 2 * a := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hf, hf_int, mul_one]
      _ = _ := min_mix_moment_constant α ha

end FPPLattice
